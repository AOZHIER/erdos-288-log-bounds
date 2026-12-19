# Erdős #288　多端点分离与大总和解的计数

> **共同研究成果（Joint Work）**：本研究稿为**袁奥（Ao Yuan，第一作者）**与**高祺凯（Qikai Gao，第二作者）**的共同研究成果。其中：**全部统计学、概率/密度分布与反集中框架部分归属于高祺凯（Qikai Gao）**；具体到本文，第 8 节与第 9.2 节所依赖的零黑箱二次形式消失阶输入（现已端到端 Lean 4 认证为 `MultiplicityPadic.lean`）直接受高祺凯的 **v11 纯初等显式消失阶界（正向 $V(w)$ 差分 + Casoratian / Wronskian + Cramer 法则）及 $d\le 15$ 证书发现 $J_0(d)=\lfloor(d^2+2d)/2\rfloor$、提出 E1-J5（$J_0(d)=O(d^2)$）目标** 启发；而本文对多端点调和线性组合脱离右段结构的反集中/分布刻画框架受高祺凯 **SE 线（脱离右尾段的确定性反集中定理）** 启发。

2026-12-19　研究稿（经本地独立反审并完成 5 处缺口/缺陷修复，26 条核心引理已由 `lean/Erdos288/MultiEndpointCore.lean` 完成 Lean 4.36.0 零 `sorry` 认证；全文渐近结论尚未经人类同行评议或 Lean 全文形式化）。采用自然对数。**全域有限性仍然开放。**

## 1　问题、贡献和边界

令 $H_0=0,\ H_n=\sum_{j=1}^n1/j$。对正号原题，计数对象为

$$
0\le x<b<c\le d,\qquad H_b-H_x+\delta=m\in\mathbb Z_{\ge1},
\qquad\delta=H_d-H_{c-1}.
$$

全篇的端点和总和均为整数。$N_\tau(X)$ 统计 $b\le X$ 且 $x\ge b^\tau$ 的全部四元组，$0<\tau<1$ 固定。$d$ 和右段长度 $h=d-c+1$ 均不截断。

**主推论。** 存在只依赖于 $\tau$ 的常数，使得

$$
N_\tau(X)\ll_\tau \exp\!\left(C_\tau(\log\log X)^{9/10}\right)
       =(\log X)^{o(1)}. \tag{1}
$$

这一结果包括 $\alpha\log b\le m\le(1-\alpha)\log b$ 的全部解，其中 $0<\alpha<1/2$ 为任意固定常数。事实上 $H_b-H_x\ge\log((b+1)/(x+1))$，所以 $x\ge b^{\alpha/2}$ 最终成立。旧的[分离研究稿](interpolation-separation.md)处理 $m\le B\exp(-C(\log B)^{2/3})$ 的有限性，其中 $B=\log b$。本文允许总和与 $B$ 同阶，但 (1) 是随 $X$ 增长的上界。第 9 节另证统一变参数版本，覆盖 $x=b^{o(1)}$ 的一部分，仍然不包括 $x=0$。

**局部常数界。** 在 $T\le\log b<2T,\ x\ge b^\tau$ 的块内，任意一个长度 $T\exp(-C'_\tau(\log T)^{9/10})$ 的实区间内的全部整数总和，合计只对应 $O_\tau(1)$ 个解。区间长度本身趋于无穷。常数界来自第 7 节不同总和的间距与第 8 节同一总和的重数。对固定 $0<\alpha<1/2$，若进一步限定 $\alpha\log b\le m\le(1-\alpha)\log b$，则只给 $M\le m\le M+M\exp(-C_\alpha(\log M)^{9/10})$ 即可得到 $O_\alpha(1)$，无需另给 $b$ 的范围，因为 $M\le\log b\le2M/\alpha$ 只需有界多个块。

核心是对**不同解相减得到的四个端点**使用同一分离定理。这样可以控制两个起点都可变的情形。固定 $x$ 则可直接用旧稿第 8 节，那里已有 $o(\log X)$，包括 $x=0$。仓库 R1 稿（[preprint.md](preprint.md)）第 2 节对 $x\ge b^\tau$ 逐总和计数给出 $O_\tau(\log X)$，本文减少了需要计入的不同总和数。

**多端点分离定理。** 固定整数 $k\ge2$、$0<\beta\le1$，令 $\epsilon_i\in\{-1,1\}$ 且 $\sum_i\epsilon_i=0$。取 $T$ 充分大，$S=\log T$，整数 $e^{\beta T}\le z_i\le e^T$。记

$$
a=\frac1{2k+2},\quad D=\lfloor c_*S^a\rfloor,\quad K=8k+32.
$$

存在只依赖于 $k,\beta$ 的 $c_*>0$ 和 $C>0$，对每个整数 $1\le m\le T\exp(-C S^{1-a})$ 一致有

$$
\left|\sum_{i=1}^k\epsilon_i H_{z_i}-m\right|>\exp(-KDT). \tag{2}
$$

允许端点相等或之间存在任意多项式关系。负整数由反转全部符号处理，**不包含零整数**。定理应用于 (1) 时取 $k=4$，只要求总和之差在 (2) 的范围内，不要求两个总和本身小。

### 证明路线

[Davis 与 Codex 的公开稿](https://itsdavis.com/solved-conjectures/results/erdos-288-harmonic-intervals/proof/)和[本地 12 月 18 日分离稿](interpolation-separation.md)使用指数多项式、整数配对和 Wronskian。原先排除端点低次代数关系的方法不能直接用于四元组。下面先在实际端点上挑出没有小整数线性关系的单项式，用若干平移覆盖更大的指数盒。随后在有理矩阵族中选取一个达到最大维数比且没有更小等比子组的空间组。它可以有代数数基，所有共轭在最后的配对估计中一并控制。这两步允许端点间存在关系。

## 2　矩阵引理

以下矩阵与数值的有理对数高度指既约分子和分母的最大绝对值与 1 取最大后求对数。矩阵按元素取最大。$D^{O(1)}$ 的常数可依赖 $k,\beta$，均与实际端点无关。为处理第 3 节的高度选择，记录以下估计对输入高度 $H\ge1$ 呈线性依赖。

**引理。** 设 $C_\lambda:\mathbb Q^s\to\mathbb Q^r$（$0\le\lambda\le D$）均单射，$s,r\le D^{O(1)}$，高度至多 $H$。在复数上取非全零子空间组 $V=(V_\lambda)$，记

$$
N(V)=\sum_\lambda\dim V_\lambda,\qquad
d(V)=\dim\sum_\lambda C_\lambda V_\lambda,\qquad
\rho=\max_V N(V)/d(V).
$$

则存在一组 $U$ 达到 $\rho$，其任何非全零真子组 $W_\lambda\subseteq U_\lambda$（至少一处真包含）均有

$$
N(W)/d(W)\le\rho-1/r^2. \tag{3}
$$

并可取一个数域 $F=\mathbb Q(\xi)$ 及各 $U_\lambda$ 的基，使 $\xi$ 为代数整数，次数至多 $D^{O(1)}$，最小多项式的对数高度至多 $D^{O(1)}H$，基向量各坐标为 $\xi$ 的整系数多项式，次数小于 $[F:\mathbb Q]$，对数高度至多 $D^{O(1)}H$。

### 2.1　先取有小有理基的最大组

比值为分母至多 $r$ 的正有理数，故最大值存在，不同值至少相差 $1/r^2$。对正整数 $A,L$，取全部独立的不定元 $Z_{\lambda ij}$，考虑分块映射

$$
(v_{\lambda j})_{\lambda,1\le j\le A}\longmapsto
  \left(\sum_{\lambda,j} Z_{\lambda ij} C_\lambda v_{\lambda j}\right)_{1\le i\le L}. \tag{4}
$$

在 $\mathbb C(Z)$ 上若有非零核向量，取各组 $A$ 列的张成空间为 $V_\lambda$。记 $K_0=(D+1)s^2$，则

$$
L d(V)\le A N(V)+K_0. \tag{5}
$$

事实上，各组以一组基和列坐标描述，核向量诸坐标在 $\mathbb C$ 上的超越次数至多 $K_0+A N(V)$。固定这些坐标后，每个 $i$ 的一组不定元满足 $d(V)$ 个独立线性条件，变量组互不相交。计入全部不定元的超越次数即得 (5)。把分母和各组秩及总像秩的非零子式同时避开即可特化，故这里的比值仍不超过 $\rho$。

令 $A=8(K_0+1)r^2$，$L=\lfloor A(\rho-1/(2r^2))\rfloor$。在一组最大组上限制各列，维数比较保证 (4) 有非零核。由 (5) 得 $N(V)/d(V)>\rho-1/r^2$，故等于 $\rho$。取有理多项式核向量，只需清分母后用一个最大秩子式及一列自由变量。矩阵大小和次数均为 $D^{O(1)}$，系数对数高度为 $D^{O(1)}H$。保持各秩所需的非零子式乘积总次数为 $D^{O(1)}$，在从零到该次数的整数网格内有非零取值。抽取特化后的列得到有小有理基的一组最大组，暂记为 $U^0$，总像为 $Y^0$。

### 2.2　在等比处得到可逆方阵

在 (4) 中将源换成各组 $U^0_\lambda$，靶换成 $Y^0$，各自使用小有理基。现在选取 $A$ 为 $d(U^0)$ 的倍数，$A>(K_0+1)r^2$ 且 $A\le (K_0+1)r^2+r$，取 $L=A\rho$。这是方阵。断言它的行列式并非零多项式。

先考虑无非零真等比子组的情形。若有非零核向量，(5) 迫使它在各组张满整个源。此时无需另记空间基，直接记各列的坐标并将一个非零坐标归一为 1，超越次数至多 $A N(U^0)-1$。同样的计数给出 $L d(U^0)\le A N(U^0)-1$，矛盾。

若有真等比子组，则取该组及其总像作子表示，另取商表示。任一商子组的原像包含已取的子组，维数和像维数分别相加，故商仍满足所有比值至多 $\rho$，且总比值为 $\rho$。特别地不存在非零组映到零。两部分都满足同一个 $A,L$ 下的方阵等式，维数更小，在复数基下按归纳行列式均非零。原矩阵为分块三角形，两个子式即使用同一组不定元，其乘积也非零。归纳完成。仍用有限整数网格取可逆有理特化 $T_0$。

### 2.3　用不变子空间选出无真等比子组的一组

写 $B_i$ 为 (4) 在上述受限空间上的各个变量系数矩阵，$\mathcal A$ 为 $T_0^{-1}B_i$ 生成的含幺复矩阵代数，作用于方阵的源空间 $M$。其生成元均为高度至多 $D^{O(1)}H$ 的有理矩阵。

若 $0\ne W\subset M$ 为不变子空间，令 $U_\lambda$ 为 $W$ 在该组所有列投影的合张成，$Y=\sum C_\lambda U_\lambda$。有

$$
W\subseteq\bigoplus_\lambda U_\lambda^{\,A},\qquad
Y^{\,L}=\sum_i B_iW\subseteq T_0W.
$$

中间等号来自每个输入列到每个输出行的独立变量。因此 $L\dim Y\le\dim W\le A\sum\dim U_\lambda\le L\dim Y$，全为等号。反之每个等比子组都给出这样的不变子空间，因为 $T_0$ 在其列空间上单射且两侧等维。故只需在 $M$ 内取一个有可控基的简单子模，即无非零真不变子空间的子模。

下面详述高度控制。用到[有限维代数的根与 Artin–Wedderburn 定理](https://fenix.tecnico.ulisboa.pt/downloadFile/1407993358927644/representations-v12.pdf#page=56)。代数可用长度至多 $(\dim M)^2$ 的生成元单词抽基，因为单词张成空间一旦停止增长便稳定。其 Jacobson 根 $J$ 是双线性型 $\operatorname{tr}_M(AB)$ 的核。理由是取 $M$ 的合成列，迹为各简单因子迹的和。所有简单类型均出现，因若仅取已出现的类型，对应的公共零化理想在 $M$ 上严格降低合成列，故为幂零理想（作用忠实），包含于根内，反向包含也成立。模根后是全矩阵代数的直积，各块迹配对乘以正重数，在特征零下非退化。

于是 $M_0=\{v:Jv=0\}$ 为非零半单子模，取核得到小有理基。非零性也可取 $J^iM\ne0$ 的最后一层。求与 $\mathcal A$ 在 $M_0$ 上作用交换的全部矩阵，仍是有理线性方程。在复数分解 $M_0=\bigoplus_\nu S_\nu\otimes\mathbb C^{m_\nu}$ 中，此交换代数为 $\bigoplus_\nu 1_{S_\nu}\otimes\operatorname{Mat}_{m_\nu}$。可选一个元素在所有重数块合计有 $\sum_\nu m_\nu$ 个不同特征值。每个特征空间都是简单子模。

这一选择可在交换代数的有理基上用小整数系数完成。若 $n=\dim M_0$，矩阵 $B$ 有 $k$ 个互异特征值 $\lambda_1,\dots,\lambda_k$（各自代数重数为正整数 $d_1,\dots,d_k$），则迹 Hankel 矩阵 $H=(\operatorname{tr}(B^{i+j}))_{0\le i,j<n}$ 的秩恰为 $k$：写 $V_k=(\lambda_a^i)_{1\le a\le k,\,0\le i<k}$，则左上 $k\times k$ 主子阵分解为 $V_k^{\mathsf T}\operatorname{diag}(d_1,\dots,d_k)V_k$（不取共轭转置，纯复对称分解），其行列式为 $(\det V_k)^2\prod_{a=1}^k d_a\ne0$，且任意列均落在这 $k$ 个特征值的张成内故秩至多为 $k$。该左上主子式在 $B$ 的系数中次数为 $\sum_{i=0}^{k-1}2i=k(k-1)<n^2$，故可用整数网格选出达到最大不同特征值数的有理元素。清分母得整矩阵 $B_{\mathrm{int}}$，取其任意特征值 $\xi$（代数整数）。它的次数和首一最小多项式高度满足引理要求，由特征多项式和根界即得。以余子式取 $\ker(B_{\mathrm{int}}-\xi I)$ 的基，投影各列、抽基并乘回原有理基，就得到所求 $U$。所有步骤只用多项式大小的矩阵、单词、子式及固定轮数的线性求解。各次清分母、行列式展开、对首一最小多项式取余，均将对数高度至多乘以 $D^{O(1)}$。最后清除有理分母即得引理中的整系数表示。由于 $B_{\mathrm{int}}$ 是整矩阵且任意嵌入 $\iota:F\hookrightarrow\mathbb C$ 保持子式为零与否，直接有 $\operatorname{rank}(B_{\mathrm{int}}-\iota(\xi)I)=\operatorname{rank}(B_{\mathrm{int}}-\xi I)$ 与 $\iota(\ker(B_{\mathrm{int}}-\xi I))=\ker(B_{\mathrm{int}}-\iota(\xi)I)$，后者仍是最大互异特征值元 $B_{\mathrm{int}}$ 的一个特征空间（因而仍为简单子模），故任意嵌入下 (3) 均成立。

## 3　按实际端点选列

反设 (2) 在某列 $T\to\infty$ 上失败。以下常数只依赖 $k,\beta$。写 $t=e^m$。令

$$
J_1=\lceil KD/\beta\rceil,\qquad M_1=\prod_i z_i^{J_1+D},\qquad
\Psi(y)=y/2-\sum_{1\le 2j\le J_1}B_{2j}y^{2j}/(2j).
$$

由 [digamma 恒等式](https://dlmf.nist.gov/5.4#E14)和[正实轴渐近余项界](https://dlmf.nist.gov/5.11#ii)，有
$H_z=\gamma+\log z+\Psi(1/z)+O(\exp(D^{O(1)})z^{-J_1-1})$。
对 $0\le\lambda\le D$，令 $P_{\lambda i}$ 为 $\exp(-\lambda\epsilon_i\Psi(y))$ 截至 $J_1$ 次的多项式。则

$$
t^{-\lambda}=\prod_i \left(z_i^{-\lambda\epsilon_i}P_{\lambda i}(1/z_i)\right)
       +O(\exp(-KDT+o(T))). \tag{4a}
$$

$\sum_i\epsilon_i=0$ 消去 $\gamma$，主项 $t^{-\lambda}\le1$。各截断误差可先看成相对误差，所有指数因子在实点趋于 1。Bernoulli 系数由生成函数三角递推有多项式对数高度，截断指数只需再清 $J_1!$ 和系数公分母的 $J_1$ 次幂。用半径 $\exp(-D^{O(1)})$ 的小圆控制指数后作 Cauchy 估计即得上述尾项。

取盒 $\mathcal B=\{0,\ldots,D\}^k$ 中的整数单项式值 $z^\alpha$。对 $H_j=D^{Lj}$，令 $s_j$ 为可选出的最大个数，使其间不存在非零整系数线性关系、系数绝对值均至多 $e^{H_j}$。指数 $L$ 为稍后选定的足够大固定整数。因 $1\le s_j\le(D+1)^k$，在 $j=O(\log D)$ 内可取 $s_j\le2s_{j+1}$。定义两组列

- $\mathbf P$ 为在较高阈值 $H_{j+1}$ 下选出的一组，长度 $s=s_{j+1}$。
- $\mathbf Q$ 为在较低阈值 $H_j$ 下选出的一组，长度 $s_j$。

不需要两组嵌套。由极大性，盒中任意单项式值都可用 $\mathbf Q$ 线性表示，系数有理且对数高度至多 $H_j$，因为加入它产生的关系中它的系数非零。

将 (4a) 乘以 $\mathbf P$，对主项通分至 $M_1$，因每维平移来自 $\alpha_i-\lambda\epsilon_i-s_i+(J_1+D)$（$0\le\alpha_i\le D,\ 0\le\lambda\le D,\ \epsilon_i=\pm1,\ 0\le s_i\le J_1$），所得非负指数每一维均在 $[0,J_1+3D]$ 内。逐坐标按 $D+1$ 作带余除法，余数单项式改用 $\mathbf Q$ 表示。于是有有理矩阵 $C_\lambda$ 和一行 $\mathbf R$，后者的项是 $z^{(D+1)\nu}\mathbf Q_l/M_1$，使

$$
t^{-\lambda}\mathbf P=\mathbf R C_\lambda+O(\exp(-3DT)),
\quad r=\#\mathbf R\le C_1 s,\quad
\|\mathbf R\|_\infty\le\exp(C_2DT). \tag{5a}
$$

$C_1,C_2$ 为只依赖 $k,\beta$ 的常数，$\nu$ 的每一维都有常数上界。多项式求和、清分母给出 $C_\lambda$ 高度至多 $D^{O(1)}H_j$，指数与 $L,j$ 无关。特别地 $D^{O(1)}H_j=\exp(O((\log D)^2))=T^{o(1)}$。

若某 $C_\lambda$ 不单射，取余子式可得非零整核向量，高度至多 $C_0' D^{C_0}H_j$。由 (5a) 它与 $\mathbf P$ 的内积绝对值至多 $\exp(-3DT+Dm+T^{o(1)})<1$，故为零。注意对所有 $j\ge0$ 均有 $H_j\ge1$；取固定整数 $L$ 严格大于这里及第 2 节引理输出高度中的所有固定幂次 $C_0$，则对充分大的 $D$ 有 $C_0'D^{C_0}H_j<D^LH_j=H_{j+1}$，得到与 $H_{j+1}$ 处选列的矛盾。

对这些矩阵应用引理。得到 $U,F,\xi$，并有

$$
(D+1)/C_1\le (D+1)s/r\le\rho\le D+1,
\qquad r\le C_1(D+1)^k. \tag{6}
$$

**关键非消失性质。** $\mathbf P$ 不会在每个非零 $U_\lambda$ 上恒为零。更强地，在每一个嵌入下，它在任何一个非零基向量上的值都非零。否则把基向量在 $1,\xi,\dots,\xi^{[F:\mathbb Q]-1}$ 上展开，内积为零意味着每个有理坐标为零，其中至少一项给出 $\mathbf P$ 的非零整系数关系，其高度至多 $C_0'D^{C_0}H_j<D^LH_j=H_{j+1}$（当 $L>C_0$ 且 $D$ 充分大）。这里没有对大高度的辅助函数系数作独立性假设。

## 4　构造整系数配对

写 $N=N(U),\ d_0=d(U)$。取

$$
n=\left\lfloor\frac{DT}{100S}\right\rfloor,\quad
\eta=\frac1{100(D+1)r^2},\quad
u=\lfloor(1-\eta)\rho n\rfloor,\quad V=\lfloor\rho n/3\rfloor.
$$

在各 $U_\lambda$ 的基上寻找向量多项式 $A_\lambda(z)=\sum_{j=0}^n a_{\lambda j}z^j/j!$，各 $a_{\lambda j}$ 坐标属于 $\mathbb Z[\xi]$，不全为零，且

$$
\mathcal F(z)=\sum_{\lambda=0}^D e^{\lambda z} C_\lambda A_\lambda(z),
\qquad \operatorname{ord}_0\mathcal F\ge u . \tag{7}
$$

在 $F$ 上未知数 $N(n+1)$，每阶方程秩至多 $d_0$，总秩至多 $ud_0$。以幂基把每个未知数表示为 $[F:\mathbb Q]$ 个有理未知数，输出也展开，秩与未知数个数都乘同一倍数，自由比例至少为 $\eta$。

**高度预算。** 第 $v$ 个导数条件可写为 $\sum_{\lambda,j}[y^j]P(\lambda+y)\, C_\lambda a_{\lambda j}=0$，取 $P(X)=X^v$。把 $0\le v<u$ 的基换成

$$
P_v(X)=\binom{X}{D+1}^{q}\binom Xl,\qquad v=q(D+1)+l,\quad 0\le l\le D .
$$

每项恰为 $v$ 次，且 $q\le n$。在 $\binom{\lambda+y}h$ 中使用 Vandermonde 卷积和
$\binom yi=(-1)^{i-1}(y/i)\prod_{j=1}^{i-1}(1-y/j)$（$i\ge1$），得 $y^j$ 的系数分母整除 $\operatorname{lcm}(1,\ldots,D+1)^j$，此性质在乘积下保持。单个平移二项式的系数绝对值和至多 $2^D$，因 $\binom yi$ 的系数绝对值和为 1。乘统一的最小公倍数的 $n$ 次幂后，整数矩阵对数大小为 $O(Dn)$，用到[素数定理的 Chebyshev 函数形式](https://dlmf.nist.gov/27.12)。因 $\xi$ 是整矩阵 $B_{\mathrm{int}}$ 的特征值（代数整数），$\mathbb Z[\xi]$ 的幂基乘法表本身已是整矩阵（高度由 $\xi$ 的首一最小多项式控制）；仅需对 $C_\lambda$ 与有理基向量作共同清分母，这部分额外高度至多 $D^{O(1)}H_j=T^{o(1)}$，且在不同 Taylor 阶重复使用。

秩至多 $(1-\eta)J$ 的整数齐次系统，若有 $J$ 个未知数且项的对数大小至多 $h_0$，则有非零整解，对数大小为 $O((h_0+\log(2J))/\eta)$。只取独立行，比较整数盒 $\{0,\dots,M\}^J$ 与至多 $(1+2JMe^{h_0})^{(1-\eta)J}$ 个像即得。乘回各基后，利用 $\xi$ 全部共轭的根界，得到所有嵌入共同满足的估计

$$
H=\max_{\iota,\lambda,j}\log\max(1,\|\iota(a_{\lambda j})\|_\infty)
       \le C_3 D^{2k+2}n\le DT/100 . \tag{8}
$$

最后先固定足够小的 $c_*$ 使 $C_3 c_*^{2k+2}\le1$，再令 $T$ 充分大。$C_3$ 可在固定 $c_*$ 前取得，因为辅助的多项式高度项只需最终小于 $Dn$。

## 5　Wronskian 强迫出现非零整数范数

暂在一个嵌入下工作。令 $W_\lambda$ 为实际 $a_{\lambda j}$ 张成的空间，$\ell=N(W)$，$r'=d(W)$。所有 $e^{\lambda z}A_\lambda(z)$ 的标量分量所张成的函数空间维数为 $\ell$，因为不同整数频率上的指数多项式线性独立，同一频率内用系数矩阵的行秩等于列秩。由同一理由 $\mathcal F$ 的分量张成维数 $r'$ 的子空间。

从原标量分量中选基。Wronskian 抽去指数因子后为次数至多 $\ell n$ 的非零多项式。非零性也可用解析函数基变换到不同首阶，再取下降阶乘 Vandermonde 行列式。换基使前 $r'$ 个函数来自 $\mathcal F$ 的分量，其在零点的阶至少为 $u$，故行列式在零点的阶至少为 $r'(u-\ell+1)$。于是

$$
r'(u-\ell+1)\le\ell n,\qquad
\ell/r'\ge(1-\eta)\rho-\ell/n>\rho-1/r^2 .
$$

这里 $\ell\le (D+1)r$，$n$ 最终超过 $D$ 的任意固定幂。由 (3) 得所有 $W_\lambda=U_\lambda$。这一步只有在第 2 节选定的无真等比子组的空间中才成立。由第 3 节非消失性质，某一频率至少一个实际系数在 $\mathbf P$ 下的像非零，故

$$
G(z)=\sum_\lambda e^{\lambda(z-m)}\mathbf P A_\lambda(z)
$$

不是零函数。因为 $m\ne0$，Wronskian 在 $m$ 处的阶 $h_m$ 满足

$$
h_m\le \ell n-r'(u-\ell+1)\le \eta\ell n+\ell^2/\rho .
$$

最后用 $r'=\ell/\rho$。于是 $h_m+\ell-1\le V$。将行列式求 $h_m$ 次导数，在 $m$ 处至少一个导数行指标至多 $V$ 的行列式非零，故有某个 $0\le v\le V$ 使

$$
I_v=n!G^{(v)}(m)=n!\sum_\lambda\mathbf P(\partial+\lambda)^v A_\lambda(m)
       \ \in\mathbb Z[\xi]\setminus\{0\}. \tag{9}
$$

指数因子在 $m$ 处为 1，且 $m$ 为整数。故只要证明每个 $v\le V$ 下所有嵌入的 $|I_v|<1$，就与非零代数整数的范数至少为 1 矛盾。

## 6　所有嵌入上的一致上界

在任一嵌入下，(5a) 和 (9) 给出

$$
I_v=n!\,\mathbf R\,\mathcal F^{(v)}(m)
   +O\!\left(e^{-3DT} n!\, e^{H+m+Dm}(D+1)^{v+O(1)}\right). \tag{10}
$$

使用了 $\|(\partial+\lambda)^v A_\lambda(m)\|_\infty\le e^{H+m}(D+1)^v$。因 $n\log n\le DT/100$，$v\log(D+1)=O(Dn\log(D+1))=o(DT)$，$Dm=o(T)$，误差趋零。

对 $\mathcal F$ 的每个标量分量 $f$，有 $|f^{(j)}(0)|\le e^{H+T^{o(1)}}(D+1)^j$，且前 $u$ 个导数为零。置 $w=u-v$，则 $w\ge c_4 Dn\ge c_5D^2T/S$，其中 $c_4,c_5>0$ 只依赖 $C_1$。当 $w\ge2(D+1)m$ 时，Taylor 尾项上界逐次至少减半，故

$$
|f^{(v)}(m)|\le
2 e^{H+T^{o(1)}}(D+1)^v\left(\frac{e(D+1)m}{w}\right)^w .
$$

由 $m$ 的上界，

$$
\log\frac{w}{e(D+1)m}\ge C S^{1-a}-O(\log S)\ge(C/2)S^{1-a},
\quad
w\log\frac{w}{e(D+1)m}\ge(c_5 c_* C/4)DT.
$$

这也验证了尾项前提。固定 $C$ 足够大使最后的系数超过 $C_2+2$。结合 $\|\mathbf R\|_\infty\le e^{C_2DT}$、(8) 和 $n!$ 的估计，(10) 的主项也趋零。所有嵌入均如此，与 (9) 矛盾，证明 (2)。

## 7　不同总和的个数

取 $T\le\log b<2T$ 的块，只保留 $x\ge b^\tau$。旧稿第 1 节独立于其插值论证，给出对所有充分大的正号解有

$$
0<\delta < b^{1-\log\log b}\le e^{-T(\log T-1)}. \tag{11}
$$

所用的是右段长度小于 $b$、半带素数的 $p^2$ 同余和对数阶 Vandermonde 差分，见[该节完整推导](interpolation-separation.md)。这里不使用 Hart 稿中的 Sander 高度推导。固定左段的右段唯一，因为右段和在 $(0,1)$ 内由左段决定，而相等的区间调和和确定同一区间，见 [Erdős–Niven 1946 定理 2](https://www.renyi.hu/~p_erdos/1946-10.pdf#page=2)。

对块内 $m_1>m_2$ 的两解，

$$
|H_{b_1}-H_{x_1}-H_{b_2}+H_{x_2}-(m_1-m_2)|\le 2e^{-T(\log T-1)}.
$$

在 (2) 中用 $2T$ 代替 $T$，取 $k=4,\ \beta=\tau/2$。全部四个端点满足下限。因为 $(\log T)^{1/10}=o(\log T)$，(11) 给出的误差最终小于 (2) 的下界。故不同总和之间至少有以下间距

$$
 m_1-m_2>2T\exp(-C_\tau(\log(2T))^{9/10}). \tag{12}
$$

总和落在 $[1,3T]$，因此不同的 $m$ 至多 $\exp(O_\tau((\log T)^{9/10}))$ 个。将 (2) 用于单组 $b,x$，取 $k=2$，还得到本块中允许的 $m$ 一致趋于无穷。这一步只为让下一节的参数趋零。

## 8　同一总和的重数

下面为便于反审，给出仓库 R1 第 2 节五组列方法在本范围内的固定次数版本。只需[二次消失阶证明](multiplicity-padic.md)中的非消失结论，省去随次数增长的条件数估计。

固定 $m$，写 $v=x+1/2,\ u=b+1/2,\ \lambda=e^{-m}$，$w=1/v,\ W=\lambda u/v$。把 $v$ 分为 $Y\le v<Y^{1.01}$ 的窗，从 $\log Y=\tau T$ 开始每步乘 $1.01$，只需 $O_\tau(1)$ 个窗。设

$$
\Phi(w)=\exp\!\left(-\sum_{j\ge1}\frac{B_j(1/2)}j w^j\right),\qquad
F_\lambda(w)\Phi(\lambda w/F_\lambda(w))=\Phi(w),\qquad F_\lambda(0)=1 .
$$

这些定义用形式级数，逐阶唯一递推，$F_0=\Phi$，每个系数为 $\lambda$ 的多项式。对任意预先固定阶 $J$，令 $U_J$ 为 $F_\lambda$ 的 $J$ 阶截断。由 [digamma 倍角公式](https://dlmf.nist.gov/5.5#E8) $\psi(v+1/2)=2\psi(2v)-\psi(v)-2\log 2$ 和[正实轴展开](https://dlmf.nist.gov/5.11#E2)有

$$
W=U_J(w)+O_J(Y^{-J-1}). \tag{13}
$$

确切地，$H_b=\gamma+\log u+\log\Phi(1/u)$ 按渐近展开理解，$x$ 同理。由 (11) 先得 $W=1+o(1)$，而 $1/u=\lambda w/W$。把 $\Phi$ 截至 $J$ 项后，真实 $W$ 与 $U_J$ 都将隐式方程满足到 $O_J(Y^{-J-1})$，对 $W$ 的导数在 1 的固定小邻域内为 $1+O_J(1/Y)$，即得 (13)。系数在 $\lambda\in[0,1]$ 上一致有界。

令 $q=\lceil 200/\tau\rceil$，$D_0=q+3$，$m_0=5q$，$M_0=3D_0^2+5q+1$，$J=5M_0$。假设同一窗有至少 $M_0$ 个解。固定 $x$ 时，两个 $b$ 的调和差至少 $e^{-2T}$，与 (11) 矛盾，所以这些点的 $v$ 两两不同。

取任意 $m_0$ 行和整数列 $(2v)^i(2u)^j$，其中 $0\le i<q,\ 0\le j\le4$。抽出行因子 $v^{D_0}$、列因子 $2^{i+j}e^{jm}$ 后，列为 $w^{D_0-i-j}W^j$。由 (13) 写成有界系数多项式列加 $O_\tau(Y^{-J-1})$。行列式展开时多项式列所选单项的幂次必须互异，否则该项为零。若选了 $l$ 列误差，用 $l(J+1)+\binom{m_0-l}2\ge\binom{m_0}2$。于是非零整数行列式必满足

$$
0\le 10qm+1.01\cdot 5qD_0\log Y-\binom{5q}2\log Y+O_\tau(1)<0,
$$

最后用 $m\le3T,\ \log Y\ge\tau T$ 及 $q\ge200/\tau$。所以所有这样的满阶子式消失。全部行上有非零多项式关系 $P(w,W)=0$，$P$ 为上述不同单项式的线性组合，总次数至多 $D_0$，将最大系数绝对值归一为 1。

令 $Q(w)=P(w,U_J(w))$，从点中取 $M_0$ 个，以 $\Omega(w)=\prod_{i=1}^{M_0}(w-w_i)$ 作多项式除法 $Q=S_0\Omega+I$，$\deg I<M_0$。系数和次数有只依赖于 $\tau$ 的界，因除式首一，商系数也有界。各节点间距至少 $Y^{-2.02}$，$Q(w_i)=O_\tau(Y^{-J-1})$，故 Lagrange 插值给出 $I$ 的系数均为 $O_\tau(Y^{-J-1+2.02(M_0-1)})$。$\Omega$ 在 $M_0$ 次以下的系数均趋零，故 $Q$ 的前 $M_0$ 个系数全趋零。

若无穷多个趋大的窗出现这种情况，取子列使 $P$ 收敛到非零 $P_\infty$。由第 7 节 $\lambda\to0$。因 $J\ge M_0$，形式级数 $P_\infty(w,\Phi(w))$ 的前 $M_0$ 项全为零。作单位上三角基变换 $W=(W-1)+1$（保持总次数 $\le D_0$ 与非零性），[二次消失阶稿](multiplicity-padic.md)第 2 节（现亦已由本仓库 `lean/Erdos288/MultiplicityPadic.lean` 机器认证）给出其阶至多 $D_0(p-2)\le D_0(p-1)<2D_0^2$，其中 $D_0+1<p\le 2(D_0+1)$ 为素数（更细地 $D_0<p\le 2D_0$ 即可使 $D_0(p-2)<2D_0^2$）。此上界小于 $M_0$，矛盾。故每个 $m$ 每块只有 $O_\tau(1)$ 组解。结合 (12)，在 $T$ 逐次加倍的块上求和，至多额外乘 $O(1+\log\log X)$，吸收入指数常数即得 (1)。

## 9　允许起点的对数比例趋于零

这一节把 $x$ 的下界推近小起点。设 $B=\log b,\ S_b=\log B$，固定 $0<\tau<1$。只在充分大的 $b$ 上使用以下函数，计数时加回有界部分。可取

$$
L(S)=S^\theta\quad (0\le\theta<1/4),\qquad\text{或}\qquad
L(S)=S^{1/4}/\log S .
$$

设 $N_{\tau,L}(X)$ 统计满足 $x\ge\exp(\tau B/L(S_b))$ 的解，令 $S_X=\log\log X$。则

$$
N_{\tau,L}(X)\le
\exp\!\left(O_{\tau,L}\!\left(S_X^{9/10} L(S_X)^{2/5}\right)\right)
=(\log X)^{o(1)} . \tag{14}
$$

特别地，第二种选择给出指数 $O_\tau(S_X/(\log S_X)^{2/5})$。也可直接计入满足
$m\le B(1-\alpha\log S_b/S_b^{1/4})$ 的解，其中 $\alpha>0$ 为固定常数，利用第 1 节积分比较并取 $\tau<\min(1,\alpha)$。

### 9.1　让单项式的各边有不同长度

沿用 (2) 的记号，但移除固定 $\beta$。设 $1<z_i\le e^T$，写

$$
R_i=T/\log z_i,\qquad
\prod_{i=1}^k R_i\le R,\qquad 1\le R=o(\sqrt S),
\qquad D=\left\lfloor c_*(S/R^2)^{1/(2k+2)}\right\rfloor.
$$

此时 (2) 的右边仍取 $\exp(-KDT)$，总和上限改为 $T\exp(-C S/D)$，其中 $c_*,C$ 只依赖 $k$。以下逐项说明变动，以免将依赖固定 $\beta$ 的常数用于变化范围。

取 $D_i=\lceil DR_i\rceil$，$J_i=\lceil KDR_i\rceil$。各变量独立使用 $J_i$ 阶截断。第 3 节的单项式盒改为 $\prod_i\{0,\dots,D_i\}$，通分母为 $\prod_i z_i^{J_i+D}$。因 $R_i\ge1$ 且 $D\ge1$，有 $D_i\ge DR_i\ge D$ 与 $J_i=\lceil KDR_i\rceil\le K\lceil DR_i\rceil=KD_i$；每个 $J_i\log z_i\ge KDT$，而 $D_i\log z_i<(DR_i+1)\log z_i\le DT+T\le2DT$。此外 $R_i\le R=o(\sqrt S)$ 保证 $\log z_i=T/R_i\gg T/\sqrt S$ 且 $J_i\log(J_iD)=O(S^{O(1)})=o(DT)$，所以 (4a)、(5a) 仍成立。通分后的指数 $\alpha_i-\lambda\epsilon_i-s_i+J_i+D$ 落在 $[0,J_i+2D+D_i]$ 内，且 $J_i+2D+D_i\le (K+3)D_i<(K+3)(D_i+1)$，按 $D_i+1$ 作带余除法所得商满足 $0\le q_i\le K+2$（只依赖 $K$，与 $R,S$ 无关），故

$$
s\ll_k D^k R,\qquad r\ll_k s,\qquad
\rho\gg_k D,\qquad \log\max(1,\|\mathbf R\|_\infty)\ll_k DT .
$$

第 2 节的小高度估计将规模参数 $D$ 改为 $S$ 即可，频率数仍然是 $D+1$。所有矩阵维数和展开长度均为 $S^{O(1)}$，第 3 节高度阈值改为 $H_j=S^{Lj}\ge1$（这里的 $L$ 是严格大于全部固定幂次 $C_0$ 的固定整数，故充分大 $S$ 时仍有 $C_0'S^{C_0}H_j<S^LH_j=H_{j+1}$）。仍然只需 $j=O(\log S)$，辅助对数高度 $\exp(O((\log S)^2))=T^{o(1)}$。没有用到代数数次数固定的假设。

第 4 节仍取 $n=\lfloor DT/(100S)\rfloor$ 和原有 $\eta$。Taylor 系统因频率未变，统一对数高度仍为 $O(Dn)$。故 (8) 改为

$$
H\ll_k D^2 r^2 n\ll_k D^{2k+2}R^2 n\le DT/100
$$

其中末步包括选小 $c_*$ 以吸收隐常数。第 5 节只需 $n$ 超过 $S$ 的任意固定幂。第 6 节中相应的对数下界为 $(C/2) S/D$，因为 $S/D\gg S^{1-1/(2k+2)}\gg\log S$，乘上 $w\gg_k D^2T/S$ 仍给出任意所需的常数倍 $DT$。这证明了变参数的分离。

### 9.2　把增长次数带回计数

在 $T\le\log b<2T$ 中，用 $2T$ 作为分离定理的尺度。两组解的 $b$ 端点各贡献至多 2，两个 $x$ 各贡献 $O_\tau(L(\log(2T)))$。故可取 $R=C_\tau L(\log(2T))^2=o(\sqrt{\log(2T)})$。以 $S=\log T$ 记块参数，得到不同 $m$ 的个数至多

$$
\exp\big(O_\tau(S^{9/10} L(S)^{2/5})\big).
$$

单组用 $k=2$ 和 $R\ll_\tau L(S)$，得所有实际出现的 $m\ge T^{1-o(1)}$。第 8 节的固定次证明要同步量化。取起始 $\log Y=\tau T/(2L(S))$，$q=\lceil 400L(S)/\tau\rceil$，沿用 $D_0,M_0,J$，它们均为 $S^{O(1)}$。窗数 $O_\tau(1+\log L(S))$。下面说明每窗同一 $m$ 仍少于 $M_0$ 点。

1. $\log\Phi$ 与 $\Phi$ 到 $J$ 阶的有理系数和共同分母的对数高度均为 $S^{O(1)}$（精确地，$|B_{2r}(1/2)/(2r)|\le (2r)^{2r}$ 且 $\Phi$ 至 $J$ 阶的公分母对数高度为 $O(J^2)=O(S)$）。在半径 $r_0=(1000J)^{-1}$ 的圆盘上，对 $|z|\le 4r_0$ 即有 $|\Phi_J(z)-1|\le1/100$ 及 $|z\Phi_J'(z)|\le1/100$。对 $|\lambda|\le2$ 与 $|w|\le r_0$，映射 $W\mapsto\Phi_J(w)/\Phi_J(\lambda w/W)$ 在 $|W-1|\le1/2$ 上自映（因 $|\lambda w/W|\le4|w|\le4r_0$）且是压缩率 $<0.03$ 的压缩映射。它的解析不动点的前 $J$ 阶就是 $U_J$。用 Cauchy 估计，所有系数、尾项常数及 $(U_J-\Phi_J)/\lambda$ 的系数模都至多 $\exp(O(J\log J))=\exp(S^{O(1)})$（末项用参数圆 $|\lambda|=2$）。在真实实点上还须核验 (11) 的误差 $\delta$ 满足 $\delta\le Y^{-J-1}$：因每个窗均有 $\log Y\le 2T$ 且 $J=5M_0\asymp_\tau L(S)^2=O_\tau(S^{1/2})$，有 $(J+1)\log Y\le 2(J+1)T=O_\tau(L(S)^2T)\ll T(S-1)\le\log(1/\delta)$（此处明确用到 $L(S)^2=o(S)$），从而 $\delta\le Y^{-J-1}$ 在块内所有窗上一致成立。结合正实轴 digamma 余项与指数化截断的同阶损失，(13) 中误差改为 $\exp(S^{O(1)})Y^{-J-1}$。
2. 令 $\tau_{\mathrm{eff}}=\tau/(2L(S))$，则 $\log Y\ge\tau_{\mathrm{eff}}T$ 且 $q=\lceil200/\tau_{\mathrm{eff}}\rceil$。五组列行列式展开中，每列多项式次数至多 $D_0+4J\le5J$，展开项数与公因子 $2^{5\binom q2+10q}$ 的总乘积至多 $m_0!(5J+2)^{m_0}\cdot 2^{O(q^2)}\cdot\exp(O(m_0 J\log J))=\exp(S^{O(1)})$，其对数远小于 $q^2\log Y\gg_\tau q^2 T/L(S)$，故第 8 节的整数行列式仍为零，给出 $\|P\|_\infty=1$ 的非零关系。令 $Q(w)=P(w,U_J(w))$，因 $P$ 关于 $W$ 的次数至多为 4，故 $\deg Q\le D_0+4J\le 5J$ 且 $\|Q\|_\infty\le\exp(S^{O(1)})$。写首一除式 $\Omega(w)=\prod_{i=1}^{M_0}(w-w_i)=w^{M_0}+R_\Omega(w)$，由于每个 $|w_i|\le Y^{-1}$，系数和满足 $\|R_\Omega\|_1\le(1+Y^{-1})^{M_0}-1\le 2M_0Y^{-1}\le1/2$（对充分大 $T$）。对多项式除法 $Q=S_0\Omega+I$（$\deg I<M_0$），按商 $S_0$ 的系数从高次到低次归纳即得 $\|S_0\|_\infty\le\|Q\|_\infty/(1-\|R_\Omega\|_1)\le2\|Q\|_\infty$（无随次数增长的指数放大！），且对所有 $0\le k<M_0$ 有 $|[w^k](Q-I)|=|[w^k](S_0R_\Omega)|\le\|S_0\|_\infty\|R_\Omega\|_1\le 4M_0Y^{-1}\|Q\|_\infty$。同时由节点间距 $\ge Y^{-2.02}$ 及 $\prod_{j\ne i}(w-w_j)$ 的系数绝对值和 $\le(1+Y^{-1})^{M_0-1}\le2$，Lagrange 插值给出 $|[w^k]I|\le 2M_0Y^{2.02(M_0-1)}\max_i|Q(w_i)|\le\exp(S^{O(1)})Y^{-J-1+2.02(M_0-1)}\le\exp(S^{O(1)})Y^{-1}$。再对 $0\le j\le4$ 利用 $U_J^j-\Phi_J^j=(U_J-\Phi_J)\sum_{a=0}^{j-1}U_J^a\Phi_J^{j-1-a}$ 及 $J\ge M_0$，得 $\max_{0\le k<M_0}|[w^k](Q(w)-P(w,\Phi(w)))|\le\exp(S^{O(1)})e^{-m}$。合并即得
   $$
   \max_{0\le i<M_0}|[w^i]P(w,\Phi(w))|
       \le \exp(S^{O(1)})(Y^{-1}+e^{-m}).
   $$
3. 经单位上三角基变换 $W=(W-1)+1$，二次消失阶界（`MultiplicityPadic.lean`）保证从 $5q$ 个单项式系数到上述 $M_0$ 个系数的 $M_0\times(5q)$ 有理矩阵列满秩。该矩阵各项分子与公分母对数高度为 $O(M_0^2)=O(S)$。取非零 $(5q)\times(5q)$ 方子式 $A$ 并清公分母得非零整行列式，从而 $|\det A|\ge\exp(-O(qM_0^2))=\exp(-S^{O(1)})$，由余子式与 Hadamard 界得 $\|A^{-1}\|_\infty\le\exp(O(qM_0^2))=\exp(S^{O(1)})$。由于 $\|P\|_\infty=1$，左边至少为 $\exp(-S^{O(1)})$，与 $m\ge T^{1-o(1)}=e^{(1-o(1))S}$ 及 $\log Y\gg_\tau e^S/L(S)$ 矛盾。

所以每个 $m$ 总共只额外花费 $S^{O(1)}$。在 $T$ 加倍的块上求和，得到 (14)。

## 10　能推出和不能推出的结论

- (12) 是跨两组解的必要条件。它允许 $m_i$ 本身都很大，也允许两个 $b$ 的比值大到指数级。固定 $\tau$ 时，$N_\tau(X)=o((\log X)^\varepsilon)$ 对所有固定 $\varepsilon>0$ 成立。
- 取任意固定 $0<\alpha<1$。$m\le (1-\alpha)\log b$ 的子族也满足 (1)，只需令 $\tau=\alpha/2$ 并补回有限例外。靠近最大总和的分支 $m/\log b\to1$ 没有被此推论覆盖。
- 若将 (2) 用于同一个 $x$ 的两解，$H_x$ 直接相消，不需要对 $x$ 作下界。但 $k=2$ 时本文只有 $5/6$ 的指数，弱于前一份专门的双端点稿的 $2/3$。不得将这些随 $X$ 增长的界写成 $O(1)$。
- 第 9 节通过改变指数盒边长保持平移次数有界。当前的代价在 $r$ 增大使整数解高度预算耗尽。另一个独立障碍是 (12) 的相对间距趋零，即使固定 $\beta$ 也不排除每个充分稀疏的块中仅有一解。
- [有限复核脚本](../diagnostics/verify_e288_multiendpoint.py)使用 Python 和 SymPy。运行 **python -B scripts/verify_e288_multiendpoint.py**。已核对三线构形的等比子组、一个 36 维矩阵代数、两个共轭简单子模、一个非零 Jacobson 根、四次范数配对、16 项居中展开、288 次单项式化简、768 个变长盒边界及五组列的缩放。有限检查不能证明任意维数的引理或渐近不等式。

**建议反审次序。** 先查第 2.2 节在相同比值下分解子表示和商表示时，方阵的同一对 $A,L$ 是否保留。再查第 2.3 节基向量的对数高度对输入 $H$ 是否线性，以及第 3 节两次选列是否足以推出非消失。最后查第 9 节变参数时的统一性。若第 9 节存在缺口，前八节的固定 $\tau$ 命题仍可单独审查。

**共同成果、文献核对与学术诚信说明。**
- 本文为**袁奥（Ao Yuan，第一作者）**与**高祺凯（Qikai Gao，第二作者）**的共同成果；全项目统计学/概率密度/反集中分析归属于第二作者高祺凯。本文第 8、9.2 节摆脱 Gabrielov（1995）Pfaffian 黑箱所调用的二次消失阶界 $J_0(d)<2d^2$（`MultiplicityPadic.lean`）受高祺凯 **v11 差分代数消没阶方法与 $J_0(d)=\lfloor(d^2+2d)/2\rfloor$ 发现** 启发，纯解析分离与计数视角受高祺凯 **SE 线反集中框架** 启发。
- 相关文献：原问题见 Erdős–Graham（1980，p. 34）；区间和唯一性见 Erdős–Niven（1946，Theorem 2）；增长总和有限性见 Davis–Codex（2026-12-12）；辅助曲线与行列式法承接 Bombieri–Pila（1989），并对照 Gabrielov（1995）、Nesterenko、Hardouin–Singer（2008）与 Lim–Steinerberger（2024/2025）。经 2026-12-19 公开文献定向检索，未见与本文定理 (1)、(2)、(14) 重复的公开结果；定向检索不构成排他性优先权保证。
- 本稿撰写与反审使用了 AI 辅助工具；26 条核心引理已由 `lean/Erdos288/MultiEndpointCore.lean` 机器认证（另调用端到端认证模块 `MultiplicityPadic.lean` 的 16 条定理），但全文渐近定理仍属纸面推导。
