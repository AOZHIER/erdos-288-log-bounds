# Erdős #288　单个额外倒数的有限性与区间调和和的指数分离

> **共同研究成果（Joint Work）**：本研究稿为**袁奥（Ao Yuan，第一作者）**与**高祺凯（Qikai Gao，第二作者）**的共同研究成果。其中：**全部统计学、概率/密度分布与反集中框架部分归属于高祺凯（Qikai Gao）**；具体到本文，将左段调和和近整数下界脱离右区间 $I_2$ 独立刻画的思路直接受高祺凯的 **SE 线（脱离右尾段的确定性反集中定理）** 启发，而第 3 节按素数分数部区间累计公共因子对数增益的积分密度刻画直接受高祺凯的 **EX-A1 / EX-A2（分母剖面密度积分 $\log\operatorname{den}(S_N)=N\int_0^1 \mathbf{1}_{F_N(t)\ne 0}\,dt + o(N)$）** 启发。

2026-12-19　研究稿（经本地独立反审与修复，并由 `lean/Erdos288/SingletonLinearFormCore.lean` 对 28 条核心引理完成 Lean 4.36.0 零 `sorry` 形式化认证；全文渐近结论尚未经人类同行评议或 Lean 全文认证）。文末列出精确算术、符号检查及外部文献原创性核对范围。**不主张已解决两个任意长度区间的有限性。**

## 1　结论与证明思路

记 $H_0=0,\ H_n=\sum_{j=1}^n 1/j$，$\|y\|=\min_{m\in\mathbb Z}|y-m|$。以下对数均为自然对数。

**定理 A（拟证）。** 对充分大的整数 $b$，一致地对 $0\le x<b$ 有

$$
\boxed{\quad \|H_b-H_x\|>\exp(-0.99 b).\quad} \tag{1}
$$

**推论 B（拟证）。** 只有有限多个整数三元组

$$
0\le x<b,\qquad c\ge1,\qquad H_b-H_x+1/c\in\mathbb Z .
$$

这里 $c$ 不限大小和位置，尤其包含用户指定的 $x=0,\ c>b$ 以及全部 $h=1$ 的正号不交解。计数按 $b\le X$，上界是绝对 $O(1)$。本证明没有算出最后一个解的位置，也没有从渐近有限性推出恰好三解。两段都可以任意增长时，仍有未处理范围。

**思路。** 设 $a=\lfloor b/7\rfloor$，$D=\operatorname{lcm}(1,\ldots,3a)$。我们构造一个正数 $I$、整数 $Q$、有理数 $P$ 和正整数 $G$，满足

$$
I=QH_b-P,\qquad G\mid Q,\qquad DP\in G\mathbb Z,
\tag{2}
$$

以及对充分大的 $a$ 有

$$
e^{-0.34a}<I<e^{-0.32a},\quad
|Q|<e^{6.55a},\quad \log G>2.70a,\quad \log D<3.01a . \tag{3}
$$

对 $x\le3a$，有 $DH_x\in\mathbb Z$。若 $|H_b-H_x-m|\le e^{-0.99b}$，则

$$
J=\frac D G\big[I-Q(H_b-H_x-m)\big]
  =\frac{Q}{G}D(H_x+m)-\frac{DP}{G}\in\mathbb Z .
$$

但 $|Q(H_b-H_x-m)|<e^{(6.55-6.93)a}=e^{-0.38a}$。因此

$$
0<J<e^{0.31a}(e^{-0.32a}+e^{-0.38a})<1
$$

对充分大 $a$ 成立，矛盾。无需预设 $Q$ 的符号。若 $3a<x<b$，则对充分大 $b$ 有 $1/b\le H_b-H_x\le\log(b/x)<0.9<1-1/b$，故 $\|H_b-H_x\|\ge\min(1/b,0.1)>e^{-0.99b}$，(1) 显然成立。故 (2) 与 (3) 足以证明定理 A。

**从 A 到 B。** 先看 $x\le3a$。对任一 $b/200<p\le b$ 的素数，设 $l=\lfloor x/p\rfloor,\ k=\lfloor b/p\rfloor$。有 $0\le l<k\le200$，因为当 $p>b/2$ 时 $p>x$，而 $p\le b/2$ 时 $kp>b-p\ge b/2>x$。对充分大 $b$，$p^2>b$ 且 $p$ 不整除有限列表中任何一个非零 $H_k-H_l$ 的既约分子或分母。于是

$$
p(H_b-H_x)\equiv H_k-H_l\ne0\pmod p .
$$

每个这样的 $p$ 都整除 $H_b-H_x$ 的既约分母。若 $H_b-H_x=m-1/c$，既约分母正是 $c$。由[素数定理](https://dlmf.nist.gov/27.12)，$\log c\ge\vartheta(b)-\vartheta(b/200)=(0.995+o(1))b$，其中 $\vartheta(y)=\sum_{p\le y}\log p$。于是 $1/c<e^{-0.99b}$，与 (1) 矛盾。

若 $x>3a$，则 $0<H_b-H_x<0.9$，$c=1$ 不可能，$c\ge2$ 时只能 $m=1$ 且 $c<10$。因 $H_b-H_x\ge1/2$，有 $x\le b e^{-1/2}$。取 $0.7b<p\le b$ 中的素数，它只在左段出现一次，且大于 $c$，无法消去。最后，每个有界 $b$ 只有有限个 $x$ 和可能的 $m$，它们确定 $c$。这证明了推论所需的全部归约。

## 2　有理函数与两个系数

全篇取

$$
b=7a+r,\qquad 0\le r\le6,\qquad g=b-6a-1=a+r-1.
$$

只需考虑 $a$ 充分大。对任意上指标用多项式约定 $\binom zj=z(z-1)\cdots(z-j+1)/j!$。设

$$
E(z)=\binom{z-1}a\binom{z+b-3a-1}g,\qquad
R(z)=\frac{b!\,E(z)}{\prod_{i=0}^{b}(z+i)}.
$$

第二个二项式正好消去 $3a+1\le i\le b-3a-1$ 这些极点。因此

$$
R(z)=\frac{b!}{a!\,g!}
\frac{\prod_{j=1}^a(z-j)}
{\prod_{i=0}^{3a}(z+i)\prod_{i=b-3a}^{b}(z+i)}
=\sum_{i=0}^b\frac{C_i}{z+i}, \tag{4}
$$

$$
C_i=(-1)^i\binom bi E(-i)
=(-1)^{i+a}\binom bi\binom{i+a}a\binom{b-3a-1-i}g\in\mathbb Z .
$$

对已消去的极点 $C_i=0$。由于 $R(z)=O_b(z^{-5a-2})$，有 $\sum C_i=0$。定义

$$
I=\sum_{k=1}^\infty R(k),\qquad Q=\sum_{i=0}^{3a} C_i,\qquad
P=\sum_{i=0}^{3a} C_i H_i+
  \sum_{i=b-3a}^{b} C_i(H_i-H_b).
$$

$R(k)=0$ 于 $1\le k\le a$，其余正整数处 $R(k)>0$。部分分式先求有限和再取极限，得 $I=-\sum_i C_iH_i=QH_b-P>0$。

左边一组显然由 $D$ 清分母。右边一组取 $j=b-i\le3a$，对 $\binom{b+t}j$ 用 Vandermonde 卷积后取 $t$ 的一次项，得

$$
\binom b j (H_b-H_{b-j})
=\sum_{l=1}^j\frac{(-1)^{l-1}}l\binom b{j-l}.
$$

因 $C_i$ 含 $\binom b j$，故 $DP$ 是整数。下面需要更精细的整除性质，特别留意 (2) 中被 $G$ 整除的是原始 $Q$，这样在 $DQ/G$ 中才能保留清除 $H_x$ 的整个 $D$。

## 3　选取素数与需要验证的局部结论

记 $\varepsilon=1/10000$。对每个素数 $p>\max(10^6,\sqrt{b+a})$，写 $a/p=j+t$，$j=\lfloor a/p\rfloor$。只用 $0\le j<32$。下表每一行实际取 $L+\varepsilon\le t\le U-\varepsilon$。第 III 行包含在第 II 行中，它使指数再加 1。令 $s_p$ 为符合的行数，取 $G=\prod_p p^{s_p}$。

| 行 | $L$ | $U$ | 作用 |
|---|---:|---:|---|
| I₁ | $1/5$ | $2/7$ | 一次整除 |
| I₂ | $2/5$ | $3/7$ | 一次整除 |
| II | $4/7$ | $2/3$ | 一次整除 |
| III | $3/5$ | $2/3$ | 在 II 上追加一次 |
| IV | $4/5$ | $1$ | 一次整除 |

固定每一行和每个 $j$，其素数都在 $[a/(j+U-\varepsilon),a/(j+L+\varepsilon)]$。对充分大 $a$，这里所有素数都超过所设的下限。由素数定理及有限和，

$$
\lim_{a\to\infty}\frac{\log G}{a}
=\sum_{\text{五行}}\sum_{j=0}^{31}
\left(\frac1{j+L+\varepsilon}-\frac1{j+U-\varepsilon}\right)
\in(2.717923,2.717924).
\tag{5}
$$

右边是有理数，可直接通分核查。又 $\log D=\psi(3a)=(3+o(1))a$，这里 $\psi$ 为第二 Chebyshev 函数。这给出了 (3) 的两个算术常数。

### 3.1　分块记号

以下 $p$ 均已入选。写 $i=hp+y,\ 0\le y<p$，将 $0\le i\le b$ 按 $h$ 分块。把 $i>b$ 的 $C_i$ 补为零。记

$$
u=a\bmod p,\quad e=g\bmod p,\quad w=3a\bmod p,\quad
z=(b-3a-1)\bmod p,\quad v=b\bmod p .
$$

本节 $e$ 是余数。各余数均取最小非负代表。因 $u=pt$ 且各区间离端点有余量，$e=u+r-1$，$\lfloor g/p\rfloor=j$。有 $z=(w+e)\bmod p$。每行所需的具体比较如下。

| 行 | 余数关系与结论 |
|---|---|
| I₁ | $v=7u+r-p,\ w=3u$，故 $v>u+e,\ w+e+u\ge p-1$ |
| I₂ | $v=7u+r-2p,\ w=3u-p$，同样 $v>u+e,\ w+e+u\ge p-1$ |
| II | $v=7u+r-4p,\ w=3u-p,\ z=4u+r-1-2p$，故 $v<z<e,\ v<w$ |
| III | 除 II 外还有 $z\ge p-1-u$，且 $\ell=z-v=e-1-z=2p-3u-1\ge0$，$2\ell<p-1-u$ |
| IV | $w=3u-2p,\ z=4u+r-1-3p$，故 $p-1-u\le z<e$ |

这些比较只需把 $u/p$ 的两个端值代入一次式，$0\le r\le6$ 的偏移小于 $\varepsilon p$。

### 3.2　块内的整除目标

记 $B_h$ 为 $h$ 块，$B_h^-=B_h\cap[0,3a]$，$B_h^+=B_h\cap[b-3a,b]$。第 4、5 节将证明

$$
p^{s_p-1}\mid C_i\quad(0\le i\le b),\qquad
\sum_{i\in B_h^\pm} C_i\equiv0\pmod {p^{s_p}}\quad\text{对每个 }h .
\tag{6}
$$

由左块求和即得 $p^{s_p}\mid Q$。对 $p\le 3a$，由于 $p^2>b$，有 $v_p(D)=1$ 和
$p H_i\equiv H_{\lfloor i/p\rfloor}\pmod p$。这里及以下，对分母不含 $p$ 的有理数照常取模。将 $pP$ 模 $p^{s_p}$ 时，可在每块把 $pH_i$ 换成 $H_h$，把 $pH_b$ 换成 $H_{\lfloor b/p\rfloor}$，因为每个 $C_i$ 已有 $s_p-1$ 个 $p$ 因子。用 (6) 就得到 $p^{s_p}\mid DP$。

对 $p>3a$，只有 I₁ 且 $j=0$ 可能，此时 $s_p=1$。这时 $D$ 没有因子 $p$，必须另证 $P\equiv0\pmod p$，见第 6 节。

## 4　一次整除与不完整块

对整数 $M$、$0\le s,e'<p$ 和 $l\ge0$，有

$$
\binom{Mp+s}{lp+e'}\equiv\binom Ml\binom{s}{e'}\pmod p.
\tag{7}
$$

这也允许负上指标。只需在形式幂级数中用 $(1+X)^{Mp+s}\equiv(1+X^p)^M(1+X)^s$。在 (4) 的三个二项式上使用 (7)，可知 $C_{hp+y}$ 模 $p$ 要非零，必须同时满足

$$
y\le v,\qquad y\le p-1-u,\qquad (z-y)\bmod p\ \ge e .
\tag{8}
$$

第一条来自 $\binom bi$，第二条来自 $\binom{i+a}a$ 在加法进位后最低位变得小于 $u$，第三条来自最后一个二项式。

**II 与 IV。** 在 II 中，$y\le v<z<e$ 使第三条不成立。在 IV 中，$y\le p-1-u\le z<e$ 同理。故各项都被 $p$ 整除。II 中还需对落在 III 的素数验证二次整除。

**I₁ 与 I₂。** 只看 $0\le y\le\min(v,p-1-u)$。写 $b-3a-1=mp+z$，其中本节的 $m$ 仅为商。以下说明最后一个二项式在这个范围内模 $p$ 可写成与 $y$ 无关的常数乘 $\binom{z-y}e$，且所有可能非零项均有 $y\le w$。

- 若 $w+e<p$，则 $z=w+e\ge p-1-u$。因 $b-3a-1-i=(m-h)p+(z-y)$，最后一个二项式在块 $B_h$ 内高位固定为 $m-h$（与 $y$ 无关），低位为 $z-y$。需要 $z-y\ge e$，即 $y\le w$。
- 若 $w+e\ge p$，则 $z=w+e-p<e$。$y\le z$ 时低位 $z-y<e$ 太小，原二项式与 $\binom{m-h-1}{j}\binom{z-y}e$ 模 $p$ 均为零。$y>z$ 时 $b-3a-1-i=(m-h-1)p+(p+z-y)$，在块 $B_h$ 内高位固定为 $m-h-1$（与 $y$ 无关），低位 $p+z-y$，后者至少为 $e$ 仍要求 $y\le w$。因 $e<p$，低位的二项式模 $p$ 与 $\binom{z-y}e$ 一致。

于是对每个 $h$，整块之和模 $p$ 是某个与 $y$ 无关的常数乘

$$
\sum_{y=0}^v(-1)^y\binom v y
                       \binom{u+y}u\binom{z-y}e .
$$

这里恢复到 $v$ 合法，因为 $p-u\le y<p$ 时 $\binom{u+y}u\equiv0$。次数至多 $u+e<v$，所以 $v$ 阶差分为零。最后一个 $b$ 块也只需 $y\le v$，故对每个 $h$ 均有 $\sum_{i\in B_h}C_i\equiv0\pmod p$。在被 $3a$ 分开的块 $B_{h_0}$ 中，模 $p$ 的非零项全部位于 $y\le w$，故 $\sum_{i\in B_{h_0}^-}C_i\equiv\sum_{i\in B_{h_0}}C_i\equiv0\pmod p$；其余块要么全在左段（$B_h^-=B_h$），要么与左段不交（$B_h^-=\emptyset$），从而对一切 $h$ 均有 $\sum_{i\in B_h^-}C_i\equiv0\pmod p$。又因两段中间 $(3a,b-3a)$ 内 $C_i=0$，对每个块 $B_h$ 均有精确划分恒等式 $\sum_{i\in B_h^-}C_i+\sum_{i\in B_h^+}C_i=\sum_{i\in B_h}C_i$（即使在 I₁ 的 $j=0,t<1/4$ 或 I₂ 的 $j=0$ 中出现 $3a$ 与 $b-3a$ 落入同一块 $B_{h_0}$ 亦然），相减即得对一切 $h$ 有 $\sum_{i\in B_h^+}C_i\equiv0\pmod p$。得 (6)。

## 5　III 行的二次整除

这里要证各块在除以 $p$ 后再求和仍是零模 $p$。先给一个一次提升公式。若 $0\le s<e<p$，则对任意整数 $M$ 和 $j\ge0$，

$$
\frac1p\binom{Mp+s}{jp+e}
 \equiv M\binom{M-1}j
      \frac{(-1)^{e-1-s}s!(e-1-s)!}{e!}\pmod p .
\tag{9}
$$

证明只需写 $(1+X)^p=1+X^p+pF(X)$，其中 $\deg F\le p-1$。模 $p^2$ 展开 $(1+X)^s(1+X^p+pF)^M$，零次项对 $jp+e$ 没有贡献。一次项只需 $[X^e](1+X)^s F(X)$，因为 $p-1+s<p+e$。该系数为 $\binom{p+s}e/p$，逐项去掉唯一的因子 $p$ 即为 (9) 的阶乘因子。负 $M$ 也适用，因为 $1+X^p$ 在形式幂级数环中可逆。

置 $N=p-1-u$，由表有 $v<z<e,\ N\le z$。在模 $p$ 计算 $C_{hp+y}/p$ 时，只有 $y\le\min(v,N)$ 可能贡献。事实上若 $y\le z$，最后一个二项式已带一个 $p$，再违反 (8) 的前两条之一就有两个 $p$。若 $y>z$，则前两条同时失败。

在可能贡献的范围内，最后一个二项式的低位为 $s=z-y$，块内高位恒定为 $m-h$（允许 $m-h\le0$）。将 (9) 用于这一项，其余两项用 (7)。因 $(-1)^y$ 与 $(-1)^{e-1-z+y}$ 中的 $y$ 符号相抵，整块除以 $p$ 后的和模 $p$ 是某个与 $y$ 无关的常数乘

$$
\sum_{y=0}^{\min(v,N)}\binom v y \binom{u+y}u
                       (z-y)!\,(e-1-z+y)! .
\tag{10}
$$

记 $\ell=z-v=e-1-z$。有恒等式

$$
\binom v y (z-y)!(e-1-z+y)!
   = v!(\ell!)^2 \binom{z-y}\ell\binom{\ell+y}\ell,\qquad
\binom{u+y}u\equiv(-1)^y\binom N y\pmod p .
$$

若 $v\le N$，则当 $v<y\le N$ 时 $0\le z-y<\ell$，故补至 $N$ 只增加零项；若 $N<v$，则 $\min(v,N)=N$ 本就止于 $N$，无需补项（且最后不完整块 $0\le y\le v$ 仍包含全部 $0\le y\le N$）。于是 (10) 恒为常数乘

$$
\sum_{y=0}^{N}(-1)^y\binom N y\binom{z-y}\ell\binom{\ell+y}\ell=0 .
$$

最后用 $2\ell<N$。所有可能有贡献的 $y$ 又满足 $y\le\min(v,N)\le v<w$，所以在 $3a$ 截断不会破坏模 $p^2$ 消失；再由每个块上的恒等式 $\sum_{i\in B_h^-}C_i+\sum_{i\in B_h^+}C_i=\sum_{i\in B_h}C_i$，右侧部分之和随之模 $p^2$ 消失。得 (6) 的二次情形。

## 6　大素数没有公分母可借时

设 $p>3a$ 且被选中。由 I₁ 且 $j=0$ 有 $b/2<p<5a$，$b=p+v$，$v<b-3a$。由于 $a,g<p$，$E(-p-y)\equiv E(-y)\pmod p$。由 (7) 与 $p$ 为奇素数，

$$
C_{p+y}\equiv-C_y\pmod p\qquad(0\le y\le v).
\tag{11}
$$

左段中 $v<i\le 3a$ 的项因 $\binom bi$ 被 $p$ 整除而模 $p$ 消失，$H_i$ 的分母不含 $p$。若 $v>3a$，则 $3a<i\le v$ 位于已消去的极点区间，$C_i=0$。故左段可以按 $0\le y\le v$ 求和。

右段若有 $b-3a\le i<p$ 的项，则 $i>v$；又由 I₁ 有 $a/p\ge 1/5+\varepsilon$，故 $b-2a=5a+r>p$，从而 $p<b-2a\le i+a<p+a$（其模 $p$ 低位 $i+a-p<a$）。因此 $\binom bi$ 与 $\binom{i+a}a$ 各有一个因子 $p$。$H_i-H_b$ 至多损失一个（仅含单个 $1/p$），乘积模 $p$ 仍消失。其余项可按 $p+y$（$0\le y\le v$）求和，若有补入的项，它们位于已消去的极点区间。注意 $H_{p+y}-H_b\equiv H_y-H_v\pmod p$，因两边相减前 $1/p$ 已消去。于是

$$
P\equiv \sum_{y=0}^v C_y H_y-
          \sum_{y=0}^v C_y(H_y-H_v)
   =H_v\sum_{y=0}^v C_y\equiv0\pmod p
$$

因为对 $v<y<p$ 有 $\binom{p+v}{y}\equiv0\pmod p$，故 $\sum_{y=0}^v C_y\equiv\sum_{i\in B_0}C_i\equiv0\pmod p$（第 4 节）。这补全了 $G\mid Q$ 与 $G\mid DP$，证明 (2)。

## 7　正级数的上下界

记 $f(t)=t\log t$，取 $f(0)=0$。对 $k\ge a+1$，由 (4) 得

$$
R(k)=\frac{b!}{a!\,g!}\,
      \frac{((k-1)!)^2(k+b-3a-1)!}
           {(k-a-1)!(k+3a)!(k+b)!}.
$$

在 $a<k\le100a$ 内用 [Stirling 公式](https://dlmf.nist.gov/5.11#i)，有 $\log R(k)=a F(k/a)+O(\log a)$，其中

$$
F(t)= f(7)+2f(t)-f(t-1)-f(t+3)+f(t+4)-f(t+7).
$$

有界的阶乘下标平移均只花费 $O(\log a)$（注：分子与分母中的 $r\log a$ 项系数均为 $2r$，精确相消），靠近零的阶乘也可用 $\log(n!)=n\log n-n+O(\log(n+2))$。$F'$ 的符号等于

$$
t^2(t+4)-(t-1)(t+3)(t+7)=-5t^2-11t+21
$$

的符号。因此最大点 $t_*=(\sqrt{541}-11)/10$ 位于 $(1.2259,1.2260)$。在 $[1.2259,1.2261]$ 上，$t-1,t,t+3,t+4,t+7$ 全落在 $[1/5,9]$，六个带号对数项均满足 $|\log u|<4$，故 $|F'|<6\times4=24$，且

$$
-0.327<F(1.226)<-0.326 .
$$

所以 $F(t_*)<-0.3236$。单取 $k=\lfloor1.226a+1/2\rfloor$（满足 $|k/a-1.226|\le1/(2a)$）便给出需要的下界。对 $k>100a$，直接用 $R(k)\le b!/(a!g!)\, k^{-5a-2}$，积分比较后总和的对数至多 $a(f(7)-5-5\log100)+O(\log a)$，远小于 $-a$。故 $e^{-0.34a}<I<e^{-0.32a}$。

## 8　左侧极点的系数和

在竖线 $\Re z=-b/2$ 右侧的留数和正是 $Q$。中间极点已在 (4) 消去，$b$ 为偶数时也没有实轴奇点落在线上。向右用大半圆封口，弧上积分因 $R(z)=O_b(|z|^{-5a-2})$ 趋零，故

$$
|Q|\le \frac1{2\pi}\int_{\mathbb R}|R(-b/2+iy)|\,dy.
$$

分子 $a$ 个线性因子在中心的距离均大于 $b/2$，分母 $6a+2$ 个因子的距离均不超过 $b/2$。每个分子因子的模相对于 $y=0$ 的放大倍数至多为任一分母因子的放大倍数。配对后保留至少两个分母因子，故

$$
|R(-b/2+iy)|\le
 \frac{|R(-b/2)|}{1+(2y/b)^2},\qquad
|Q|\le (b/4)|R(-b/2)|.
$$

令 $B=b/2$。中心模为
$$
|R(-B)|=\frac{b!}{a!g!}
  \frac{\Gamma(B+a+1)}{\Gamma(B+1)}
  \left(\frac{\Gamma(B-3a)}{\Gamma(B+1)}\right)^2 .
$$

再次用 Stirling 公式，

$$
\log |R(-B)|
=a\left(f(7)+f(9/2)+2f(1/2)-3f(7/2)\right)+O(\log a).
$$

括号内数值位于 $(6.5425,6.5426)$，故最终 $|Q|<e^{6.55a}$。由此 (3) 全部成立，结合第 1 节得到 (1) 及单项有限性。

## 9　复现、证据范围与未解部分

[精确检查脚本](../diagnostics/verify_e288_singleton_form.py) 使用 Python 标准库和可选 SymPy。命令为 **python -B scripts/verify_e288_singleton_form.py --symbolic**。第 5、7、8 节的常数均可用有理数区间复核。具体地，对 $q>0$ 令 $y=(q-1)/(q+1)$，用
$$
\left|\log q -2\sum_{i=0}^{M-1}\frac{y^{2i+1}}{2i+1}\right|
\le\frac{2|y|^{2M+1}}{(2M+1)(1-y^2)}
$$
即可，不必根据浮点数取舍。有限检查另覆盖 (4) 的留数、(6) 的两段分别截断、(9) 的负上指标、(11) 的配对及七种 $r$。程序没有证明素数定理何时给出足够余量，没有枚举到最后一个解，也没有对本文作形式化认证。

**与原题的距离。** 证明只使用单项 $1/c$ 的分子恰为 1。右段长度 $h\ge2$ 时，左段的巨大既约分母只能给出 $h\log d\ge(1-o(1))b$ 一类约束，右段和不保证小于 $e^{-0.99b}$。因此本文没有解决两段长度均可变的原始问题。反审优先查第 5 节的一次提升、最后不完整块的消失、第 6 节的 $p$ 分母和第 8 节的留数估计。

**研究背景、共同归属与学术诚信说明。**
- **共同成果与高祺凯（Qikai Gao）贡献归属**：本文系**袁奥（第一作者）**与**高祺凯（第二作者）**的共同研究成果，项目中的统计学、反集中与分母剖面密度分布分析归属于第二作者高祺凯。本文定理 A 将左段调和和 $\|H_b-H_x\|$ 脱离右段 $I_2$ 独立建立一致下界的切入点受高祺凯 **SE 线（脱离右尾段的近整数反集中框架）** 启发；第 3 节将素数区间整除性转化为分段分数部密度的对数增益 $\lim_{a\to\infty}(\log G)/a=\sum_{j=0}^{31}\sum_{\text{rows}}(\frac{1}{j+L+\varepsilon}-\frac{1}{j+U-\varepsilon})$ 受高祺凯 **EX-A1 / EX-A2 分母剖面密度积分 $\Phi(\alpha)$** 启发。
- **相关文献与方法谱系（截至 2026 年 12 月公开文献核对）**：
  1. 原问题源自 P. Erdős 与 R. L. Graham（1980，p. 34, item (a)）；单项调和数非整性见 Theisinger（1915）/ Kürschák（1918）；区间和唯一性见 Erdős–Niven（1946，Theorem 2）。
  2. 单项 $h=1$ 的 $p^2$ 同余筛与 CRT 归约先见 R. Zeraoulia（2026，DOI `10.13140/RG.2.2.10862.47684/1`）；$b\le 20{,}000$ 枚举及三个已知解记录见 D. Canter / GPT-6.2 / Meta Muse（2026-11-20）；增长总和有限性见 [Davis–Codex 公开研究稿](https://itsdavis.com/solved-conjectures/results/erdos-288-harmonic-intervals/)（2026-12-12）。本文不使用上述外部有限性定理，也不依赖多端点稿。
  3. 互补上逼近方向：J. Lim 与 S. Steinerberger（2024; *Mathematika* 2025，Erdős #314）证明了 $\liminf_{n\to\infty} n^2|H_{m_n}-H_n-1|=0$；本文定理 A 在相反的“一致下界”方向给出 $\|H_b-H_x\|>\exp(-0.99b)$。
  4. 调和数分母与素数分布文献见 P. Shiu（2016）、D. W. Boyd（1994）、A. Eswarathasan & E. Levine（1991）、C. Sanna（2016）及 B.-L. Wu, Y.-G. Chen, X.-H. Yan；本文第 2–8 节的有理函数留数线性型与分母公因子削减在方法论上承接 Hata、Rhin–Viola、Rivoal、Zudilin、Sondow 与 Aptekarev 在 $\zeta(k)$ 与 Euler 常数 $\gamma$ 无理性研究中的 Padé/超几何线性型传统，但将中间极点消去有理函数 $R(z)$ 与五区间模 $p^2$ 一次提升公因子 $G$ 应用于一致下界 $\|H_b-H_x\|>e^{-0.99b}$ 及 $h=1$ 无条件有限性系本共同研究的独立推导（经 2026-12-19 公开文献定向检索未见重复，亦不作排他性优先权声明）。
- **AI 辅助披露与形式化范围**：本稿撰写与红队反审使用了 AI 辅助工具；28 条核心算术/代数/分析引理（含全整数一般化 Lucas 定理 (7)、模 $p^2$ 一次提升 (9)、Vandermonde 清分母、五区间仿射余数表、§6 大素数配对、§7 $|F'|<24$ 与 §8 轮廓衰减）已由 `lean/Erdos288/SingletonLinearFormCore.lean` 机器认证，但 PNT、Stirling 与复留数积分仍属纸面证明。
