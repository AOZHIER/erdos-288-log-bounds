# Effective Constants for Harmonic Interval Counts

**Ao Yuan (袁奥, First Author) and Qikai Gao (高祺凯, Second Author)** · Companion Note to [preprint.md](preprint.md) · 18 December 2026 *(updated 19 December 2026 for joint authorship; see [SOURCES.md](../SOURCES.md))*

## Overview

In the main preprint [preprint.md](preprint.md), Lemma 1 (§1) and the fixed-$D$ branch of Lemma 2 (§2.3) rely on contradiction, subsequence extraction, and compactness, leaving the implied constants in the counting theorems ineffective. This note removes every non-constructive step:

1. **Section 1** proves an **Effective Lemma 1** valid for all integers $D\ge 1$, giving explicit computable positive integers $A$ and $C$ via a $1001$-step graded-lexicographic induction and a $5$-step gap ladder (with no contradiction, subsequences, or small-$D$ compactness).
2. **Section 2** propagates these effective constants through §S and §2–§6 using Rosser–Schoenfeld explicit prime bounds and Mahler's transcendence measure for $e$, rendering all counting upper bounds effectively computable.
3. **Section 3** records the scope of this effectivization: computable counting bounds still do not yield finiteness or an effective bound on the largest solution.

Notation follows [preprint.md](preprint.md). Several key combinatorial and algebraic inequalities used below are formally verified in Lean 4 in [R1AnalyticCore.lean](../lean/Erdos288/R1AnalyticCore.lean) and [R1Core.lean](../lean/Erdos288/R1Core.lean).

---

## 1. Effective Lemma 1 for all $D\ge 1$

**Theorem (Effective Lemma 1).** There exist explicit, effectively computable positive integers $A$ and $C$—determined by the finite recursion below without contradiction, subsequences, or compactness—such that for **every** integer $D\ge 1$ and every complex polynomial $P(w,Y)$ of bidegree at most $(D,4)$,
$$
 [P(w,G(w/D))]_{AD}\ \ge\ e^{-CD}\|P\|.
$$

### 1.1. Explicit auxiliary bounds (valid for all $D\ge 1$)

Throughout this section we set $h=3$ and $m_0=10$. These match §1.2 of [preprint.md](preprint.md): when $r=|I|\le 5$, the Wronskian-type matrix $M_{v,j}=(\partial_w+jY_0)^v a_j$ ($0\le v<r$) involves at most $Y_{r-2}\le Y_3$, and $\det M$ has total $Y$-degree at most $r(r-1)/2\le 10$.

1. **Truncation bounds for $U^{(i)}$ ($0\le i\le 3$) and $g^{\pm 1}$.**
   Let $a\ge 1$ be an integer and $0\le n\le aD$, and put $j=n+i+1\le aD+4\le (a+4)D$.
   - For $j=1$, $|[w^1]S(w/D)|=\frac{1}{2D}\le 1$.
   - For even $j\ge 2$, using $|B_j|=\frac{2j!\zeta(j)}{(2\pi)^j}\le \frac{4j!}{(2\pi)^j}$ and $(j-1)!\le j^j$,
     $$
      |[w^j]S(w/D)|=\frac{|B_j|}{j D^j}\le 4\left(\frac{j}{2\pi D}\right)^j\le 4(a+4)^{(a+4)D}.
     $$
   - Since $[w^n]U^{(i)}(w)=\frac{(n+i+1)!}{n!}[w^{n+i+1}]S(w/D)$, with $\frac{(n+i+1)!}{n!}\le ((a+4)D)^4\le (a+4)^{4D}e^{4D}$ (using $D\le e^D$) and $4\le e^{2D}$, we obtain uniformly for all $D\ge 1$ and $0\le i\le 3$,
     $$
      [U^{(i)}]_{aD}\le e^{K_U(a)D},\qquad K_U(a):=\lceil 6+(a+8)\log(a+4)\rceil.
     $$
   - For $g(w)^{\pm 1}=\exp(\pm S(w/D))$, set $C_a=a+1$. Then $|[w^j]S(w/D)|\le C_a^j$ for every $1\le j\le aD$ (since $4(a/(2\pi))^j<a^j<C_a^j$ for $j\ge 2$). The degree-$aD$ truncation $S_{aD}(w/D)$ therefore satisfies $|S_{aD}(w/D)|\le 1$ on $|w|=\frac{1}{2C_a}$, so Cauchy's estimate yields, for all $D\ge 1$,
     $$
      [g^{\pm 1}]_{aD}\le e\cdot (2C_a)^{aD}\le e^{K_g(a)D},\qquad K_g(a):=\lceil 1+a\log(2(a+1))\rceil.
     $$

2. **Explicit polynomial grid and product-norm bounds.**
   Let $p\in\mathbb C[w]$ be nonzero with $\deg p\le d_0$ ($d_0\ge 1$), and let $u_0<\cdots<u_{d_0}$ lie in $[-B,B]$ with consecutive spacing at least $\kappa/d_0$ ($\kappa>0$). By Lagrange interpolation, each numerator $\prod_{j\ne i}(w-u_j)$ has coefficients bounded by $(1+B)^{d_0}$, while each denominator satisfies
   $$
    \prod_{j\ne i}|u_i-u_j|\ge (\kappa/d_0)^{d_0}\,i!(d_0-i)!\ge \left(\frac{\kappa}{2e}\right)^{d_0}
   $$
   (verified in Lean 4 as `J_sorted_grid_lagrange_denom` and `J_factorial_cancellation`). Since $d_0+1\le 2^{d_0}$,
   $$
    \|p\|\le \left(\frac{4e(1+B)}{\kappa}\right)^{d_0}\max_{0\le i\le d_0}|p(u_i)|.
   $$
   Consequently, on any such grid at most $d_0$ points satisfy $|p(u)|<\big(\frac{4e(1+B)}{\kappa}\big)^{-d_0}\|p\|$.
   - *Pole grid (§1.2 below).* With $B=1$, $d_0=qD$, and $\kappa=1/(9q)$, good points satisfy $|p(u)|\ge (72eq)^{-qD}\|p\|$.
   - *Product norm (§1.3 below).* For $r\le 5$ polynomials $a_j$ ($j\in I$) of degree at most $D$, take $5D+1$ equally spaced points in $[0,1]$ ($B=1$, $d_0=D$, $\kappa=1/5$). A common good point $u^*\in[0,1]$ satisfies $|a_j(u^*)|\ge (40e)^{-D}\|a_j\|$ for all $j\in I$, while $\big|\prod_{j\in I} a_j(u^*)\big|\le (5D+1)\big\|\prod_{j\in I} a_j\big\|\le 6^D\big\|\prod_{j\in I} a_j\big\|$. Hence
     $$
      \left\|\prod_{j\in I} a_j\right\|\ge e^{-K_{\mathrm{prod}}D}\prod_{j\in I}\|a_j\|,\qquad
      K_{\mathrm{prod}}:=\lceil 5\log(40e)+\log 6\rceil = 26.
     $$

3. **Explicit triangular substitution polynomials $C_{ji}(w)$ ($0\le i\le j\le 3$).**
   With $H=1+4qw$ and $\partial_t=H^2\partial_w$, direct differentiation yields:
   - $C_{00}=H^2$;
   - $C_{11}=H^4$, $C_{10}=8qH^3$;
   - $C_{22}=H^6$, $C_{21}=24qH^5$, $C_{20}=96q^2H^4$;
   - $C_{33}=H^8$, $C_{32}=48qH^7$, $C_{31}=576q^2H^6$, $C_{30}=1536q^3H^5$.

   In every case, $\deg C_{ji}\le 2j+2\le 8$.

### 1.2. Effective §1.1: 1001-step graded-lexicographic induction

Order all $\binom{10+4}{4}=1001$ monomials $Y^\alpha$ in $Y_0,Y_1,Y_2,Y_3$ of total degree at most $10$ by graded lexicographic order ($Y_3>Y_2>Y_1>Y_0$) as $\alpha^{(0)}=0<\alpha^{(1)}<\cdots<\alpha^{(1000)}$.

**Proposition (Effective §1.1).** There exist explicit computable functions $a_k,c_k:\mathbb Z_{\ge 1}\to\mathbb Z_{\ge 1}$ ($0\le k\le 1000$) such that for all integers $D\ge 1$, $q\ge 1$, and every complex polynomial $P(w,Y)=\sum_{j=0}^k c_j(w)Y^{\alpha^{(j)}}$ with $\deg c_j\le qD$,
$$
 [P(w,U,U',U'',U''')]_{a_k(q)D}\ge e^{-c_k(q)D}\|P\|.
$$

*Proof by finite induction on $k$.*

- **Base case $k=0$.** Here $P(w,Y)=c_0(w)$ with $\deg c_0\le qD$, so $[c_0]_{qD}=\|c_0\|=\|P\|$, and we set
  $$
   a_0(q)=q,\qquad c_0(q)=1.
  $$

- **Inductive step $k-1\to k$ ($1\le k\le 1000$).** Write $\alpha=\alpha^{(k)}$, $m=|\alpha|\in[1,10]$, $l=\max\{i:\alpha_i>0\}\in[0,3]$, and $W=(h+2)m=5m\le 50$. By homogeneity assume $\|P\|=1$, and put $c(w)=c_k(w)$ and $\widetilde P=P-c(w)Y^\alpha$.

  1. *Degree constant $q'$ for $P^\flat$.* With $d_0=qD$, $J=4qD$, and $\deg C_{ji}\le 8$, the polynomial $P^\flat=cP^*-R^W\Lambda P$ has $w$-degree at most $(4W+2)qD+8m\le q'D$, where
     $$
      q':=(4W+2)q+8m\le 202q+80.
     $$
     Set $a_*(q):=\max\big(a_{k-1}(q),\,a_{k-1}(q')\big)$ and define $a_k(q):=a_*(q)$.

  2. *Lower bound on $\|P^\flat\|$ from the pole grid.* Writing the inverse substitution $c(w)=\sum_{s=0}^{d_0}\widetilde c_s w^s(1-4qw)^{d_0-s}$ gives $\|\widetilde c\|\ge (d_0+1)^{-1}(1+4q)^{-d_0}\|c\|\ge (2+8q)^{-qD}\|c\|$. On the $2d_0+1$ poles $u=-D/\nu$ ($d_0\le\nu\le 3d_0$), consecutive spacing satisfies $\frac{D}{\nu(\nu+1)}>\frac{1}{9q d_0}$ and $|H(u)|\ge 1/3$. By §1.1(2), there exists a common good point $u$ with
     $$
      |c(u)|\ge (72eq)^{-qD}\|c\|,\qquad |\widetilde c(u)|\ge (72eq)^{-qD}(2+8q)^{-qD}\|c\|.
     $$
     Since $\nu/D\ge 1$, $W-2\ge 3$, $\sum_j(2j+2)\alpha_j\le 8m\le 80$, and $(J-1)!/(2J)^{J-1}\ge (4e)^{-J}$ for $J=4qD\ge 4$ (combined with the Lean-verified bound `J_pole_factorial_bound`), the exact Taylor coefficient of order $W-l-2$ at $u$ of $B(w):=[Y^{\alpha-e_l}]P^\flat$ satisfies
     $$
      \big|[(w-u)^{W-l-2}]B\big|\ge \frac{1}{D}\cdot 3^{-80}\cdot (72eq)^{-2qD}(2+8q)^{-qD}(4e)^{-4WqD}\|c\|^2.
     $$
     Because $|u|\le 1$ and $\deg B\le q'D$, Taylor translation satisfies $\big|[(w-u)^{W-l-2}]B\big|\le (q'D+1)2^{q'D}\|B\|\le 4^{q'D}\|B\|$. Absorbing $D\le e^D$ and $3^{80}\le e^{88D}$ gives, for all $D\ge 1$,
     $$
      \|P^\flat\|\ge \|B\|\ge e^{-K_{\mathrm{flat}}(q)D}\|c\|^2,
     $$
     where $K_{\mathrm{flat}}(q):=\lceil 89+2q\log(72eq)+q\log(2+8q)+200q\log(4e)+(202q+80)\log 4\rceil$.

  3. *Upper bound on $[P^\flat|_U]_{a_* D}$.* Using the $\ell^1$ norms $\|c\|_1\le 2^{qD}$, $\|H^{d_0}\|_1=(1+4q)^{qD}$, $\|R^W\|_1\le (1+4q)^{200qD}$, $\|\Lambda\|_1\le 2^{qD}(1+4q)^{qD+80}$, and the binomial substitution estimate $[(P|_U)(t)]_{a_* D}\le (1+4q)^{a_* D}[P|_U]_{a_* D}$, we obtain
     $$
      [P^\flat|_U]_{a_* D}\le e^{K_{\mathrm{sub}}(a_*,q)D}[P|_U]_{a_* D},
     $$
     where $K_{\mathrm{sub}}(a_*,q):=\lceil 1+q\log 2+(201q+a_*+80)\log(1+4q)\rceil$.

  4. *Upper bound on $[cY^\alpha|_U]_{a_* D}$.* Since $m\le 10$, convolution of at most $10$ series through degree $a_* D$ introduces a factor at most $(a_* D+1)^9\le e^{9(1+\log(a_*+1))D}$. Together with $\|c\|_1\le 2^{qD}\|c\|$ and §1.1(1),
     $$
      [cY^\alpha|_U]_{a_* D}\le \|c\|\,e^{K_{\mathrm{term}}(a_*,q)D},
      \qquad K_{\mathrm{term}}(a_*,q):=\lceil q\log 2+10 K_U(a_*)+9(1+\log(a_*+1))\rceil.
     $$

  5. *Two-case synthesis.* Put $\gamma_1:=c_{k-1}(q)+K_{\mathrm{term}}(a_*,q)$ and $\delta_1:=\frac{1}{4}e^{-\gamma_1 D}$.
     - *Case 1 ($\|c\|<\delta_1$).* Since $\delta_1\le 1/4$ and $\|P\|=1$, we have $\|\widetilde P\|=1$. The induction hypothesis on $\widetilde P$ gives $[\widetilde P|_U]_{a_{k-1}(q)D}\ge e^{-c_{k-1}(q)D}$, so
       $$
        [P|_U]_{a_* D}\ge [\widetilde P|_U]_{a_{k-1}(q)D}-[cY^\alpha|_U]_{a_* D}\ge \frac{3}{4}e^{-c_{k-1}(q)D}.
       $$
     - *Case 2 ($\|c\|\ge \delta_1$).* Step 2 yields $\|P^\flat\|\ge \frac{1}{16}e^{-(K_{\mathrm{flat}}(q)+2\gamma_1)D}$. Applying the induction hypothesis to $P^\flat$ (whose leading monomial is at most $\alpha^{(k-1)}$ and $w$-degree is at most $q'D$) and combining with Step 3 gives
       $$
        [P|_U]_{a_* D}\ge \frac{1}{16}e^{-(c_{k-1}(q')+K_{\mathrm{flat}}(q)+K_{\mathrm{sub}}(a_*,q)+2\gamma_1)D}.
       $$

     Setting $c_k(q):=c_{k-1}(q')+K_{\mathrm{flat}}(q)+K_{\mathrm{sub}}(a_*,q)+2\gamma_1+3$ (using $e^{-3D}\le e^{-3}<\frac{1}{16}$), both cases yield $[P|_U]_{a_k(q)D}\ge e^{-c_k(q)D}\|P\|$. $\square$

### 1.3. Effective §1.2: 5-step gap ladder

Let $P(w,g)=\sum_{j=0}^4 a_j(w)g(w)^j$ with $\deg a_j\le D$ and $\|P\|=\max_{0\le j\le 4}\|a_j\|=1$. For any nonempty subset $I\subseteq\{0,1,2,3,4\}$ of size $r=|I|\in\{1,\ldots,5\}$, put $P_I=\sum_{j\in I} a_j g^j$ and form the $r\times r$ matrix $M_{v,j}=(\partial_w+jY_0)^v a_j$ ($0\le v<r$, $j\in I$).

1. **Lower bound on $[(\det M)|_U]_{A_0 D}$.** The coefficient of $Y_0^{r(r-1)/2}$ in $\det M$ is $\prod_{j\in I} a_j\prod_{i<j}(j-i)$, so §1.1(2) gives $\|\det M\|\ge e^{-26D}\prod_{j\in I}\|a_j\|$. Because $\det M$ involves only $Y_0,\ldots,Y_3$, has total $Y$-degree at most $10$, and has $w$-degree at most $5D$, setting $A_0:=a_{1000}(5)$ and $C_0:=c_{1000}(5)$ in Effective §1.1 gives
   $$
    [(\det M)|_U]_{A_0 D}\ge e^{-(C_0+26)D}\prod_{j\in I}\|a_j\|.
   $$

2. **Transfer to $[P_I]_{(A_0+4)D}$.** By the Wronskian derivation identity (verified in Lean 4 as `J_wronskian_derivation_rule`), choosing any $j_1\in I$ yields
   $$
    (\det M)|_U = g^{-j_1}\sum_{v=0}^{r-1} (\operatorname{adj} M)_{j_1,v}|_U\cdot \partial_w^v P_I.
   $$
   Each entry $M_{v,j}|_U$ is bounded through degree $A_0 D$ explicitly in terms of $K_U(A_0)$, and $g^{-j_1}$ is bounded via $K_g(A_0)$. Hence there is an explicit positive integer $K_{\mathrm{wr}}$ (depending only on $A_0,C_0$) such that for every $D\ge 1$ and every nonempty $I$,
   $$
    [P_I]_{(A_0+4)D}\ge e^{-K_{\mathrm{wr}}D}\prod_{j\in I}\|a_j\|.
   $$

3. **5-step gap ladder.** Set $A:=A_0+4$. For the at most $4$ omitted indices $j\notin I$, §1.1(1) provides an explicit integer $K_{\mathrm{tail}}$ (determined by $K_g(A)$) such that
   $$
    [P-P_I]_{AD}\le 4 e^{K_{\mathrm{tail}}D}\max_{j\notin I}\|a_j\|.
   $$
   Define five explicit thresholds for each $D\ge 1$:
   $$
    \tau_1=1,\qquad \tau_{r+1}:=\frac{1}{8}e^{-(K_{\mathrm{wr}}+K_{\mathrm{tail}})D}\,\tau_r^r \qquad (r=1,2,3,4).
   $$
   Clearly $\tau_{r+1}\le \tau_r$ and $\max_{0\le j\le 4}\|a_j\|=1=\tau_1$. By the gap-ladder lemma (verified in Lean 4 as `J_effective_gap_ladder`), there exists a nonempty subset $I\subseteq\{0,1,2,3,4\}$ of size $r=|I|\in\{1,\ldots,5\}$ such that $\|a_j\|\ge \tau_r$ for all $j\in I$ and $\|a_j\|<\tau_{r+1}$ for all $j\notin I$. Therefore
   $$
    [P_I]_{AD}\ge e^{-K_{\mathrm{wr}}D}\tau_r^r,\qquad
    [P-P_I]_{AD}\le 4e^{K_{\mathrm{tail}}D}\tau_{r+1}=\frac{1}{2}e^{-K_{\mathrm{wr}}D}\tau_r^r\le \frac{1}{2}[P_I]_{AD}.
   $$
   By the reverse triangle inequality,
   $$
    [P]_{AD}\ge \frac{1}{2}e^{-K_{\mathrm{wr}}D}\tau_5^5 = 2^{-616}e^{-(206 K_{\mathrm{wr}}+205 K_{\mathrm{tail}})D}\ge e^{-CD},
   $$
   where $C:=206 K_{\mathrm{wr}}+205 K_{\mathrm{tail}}+427$ (since $616\log 2<427$). This holds uniformly for **every** $D\ge 1$, eliminating both subsequence extraction and small-$D$ compactness. $\square$

---

## 2. Effectivization of §S and §2–§6

With explicit integers $A,C$ from Effective Lemma 1 in hand, every remaining section of [preprint.md](preprint.md) becomes effectively computable:

1. **Section S (two-signed scale separation).** Every algebraic, divisibility, and moment step in §S already uses explicit constants ($10^{-4}$, $M_0=\lceil 100rt\rceil$, $M_0^{4r}\le b^{0.012}$). The sole asymptotic ingredient is the prime number theorem, which can be replaced by the explicit bounds of Rosser and Schoenfeld (1962):
   - $\frac{x}{\log x}(1+\frac{1}{2\log x})<\pi(x)<\frac{x}{\log x}(1+\frac{3}{2\log x})$ for $x\ge 59$, giving an explicit half-band prime count $\pi(b)-\pi(b/2)>0.49\,b/\log b$ for all $b\ge B_1$;
   - $\psi(x)=\log D_{\lfloor x\rfloor}<1.03883\,x$ for all $x>0$, giving an explicit constant $C_0=1.03883$ in (S1).

   This yields an explicit threshold $B_S$ and explicit scale-separation constants.

2. **Section 2 (local lemma).** Fix $A,C$ from Effective Lemma 1, then fix $a=2A+11$ and $P_0=10^6 a$.
   - *Large-$D$ branch.* Effective Lemma 1 makes the contradiction in §2.3 completely explicit once $k\ge (C+K_1)D$ and $MR/2\ge (C+K_2)D$, yielding an explicit threshold $T\ge T_1$.
   - *Bounded-$D$ branch (eliminating compactness).* Whenever $k\ge K_0(D):=(C+K_1)D+2$, equation (2) ($[F_\lambda(w/D)-g(w)]_K \le e^{-k+O(D)}$) together with Effective Lemma 1 directly gives $[P(w,F_\lambda(w/D))]_{AD}\ge \frac{1}{2}e^{-CD}$, without invoking Hermite's theorem. In the remaining range $k<K_0(D)$, the definition $D=\lceil 200(1+k/\ell)\rceil+3$ forces $D\le 204$ and $1\le k<K_0(204)$ as soon as $\ell>200(C+K_1+2)$, leaving only **finitely many explicit pairs** $(D,k)$. For each such pair, the full-column minor $\mu_D(\lambda)\in\mathbb Q[\lambda]$ has explicit degree at most $5(D+1)AD$ and explicit rational height; applying **Mahler's (1932) explicit transcendence measure** for $e$ yields an explicit positive lower bound $|\mu_D(e^{-k})|\ge \exp(-C_{\mathrm{Mah}}(D,A,k))>0$, eliminating compactness completely.

3. **Sections 3–6 (counting theorems).** Substituting the effective versions of §S and §2 into §3–§6—and replacing the half-band prime bound in §5 either by Rosser–Schoenfeld or directly by the elementary Lean-verified bound `C5_elementary_den_lower_bound` ($2^b<Q^6\implies \log Q>\frac{\log 2}{6}b$, with $\delta\le e^{-b/(10U)}$ and $\log M<b/(12U)$)—produces explicit computable constants $C_0,C_1,C_2,C_L$ for all counting inequalities in the Main Theorem and in §6.

---

## 3. Scope and numerical perspective

Two mathematical distinctions should be kept clear:

- **Theoretical vs. numerical size.** Because the induction in §1.2 executes $1001$ steps and increases the degree multiplier $q\mapsto 202q+80$ at each step, the resulting explicit integers $A$ and $C$ are effectively computable (iterated-exponential in size) but far too large to narrow finite computational searches.
- **Effective counting bounds vs. effective finiteness.** Effective constants yield computable upper bounds such as $A(X)\le C_1\log X+C_1'$ for all $X\ge 2$, quantifying the density of solutions as $O(\log X/X)$. Because $\log X\to\infty$, this still does not prove finiteness or yield an effective bound on the largest solution; finiteness of Erdős–Graham Problem #288 (including the singleton variant) remains open.

---

**Acknowledgments.** AI systems—specifically **Gemini 4 Neon** (Antigravity), **GPT-6.3 Astra** (Codex), and **DeepSeek V4.1 Flash (1214)** (`dsh`)—assisted with drafting, verification, and Lean 4 formalization of the auxiliary lemmas cited above.
