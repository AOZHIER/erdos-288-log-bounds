# Logarithmic Counts and Scale Separation for Harmonic Intervals

**Ao Yuan (袁奥, First Author) and Qikai Gao (高祺凯, Second Author)** · Joint Research Preprint · 18 December 2026 *(updated 19 December 2026 for joint authorship & statistical attribution to Qikai Gao; see [SOURCES.md](../SOURCES.md))*

## Abstract

We establish upper bounds for the number of integer solutions to the harmonic-interval problem of [Erdős and Graham (1980, p. 34)](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=30), which asks whether there are only finitely many disjoint pairs of harmonic intervals whose sums add to an integer. Counting full tuples $(x,b,c,d)$ with $0\le x<b<c\le d$, $b\le X$, and $(H_b-H_x)+(H_d-H_{c-1})\in\mathbb Z$, we prove $N(X)\ll (\log X)^2/\log\log X$ overall, $N(X,U)\ll U\log(2U)\log X$ uniformly for right-interval length $L=d-c+1\le U$, and $N_L(X)\ll_L \log X$ for every fixed length $L$, with no restriction on the right endpoint, total sum, or left start. In particular, the unrestricted-position singleton variant satisfies $A(X)\ll \log X$, and under the alternative cutoff $d\le X$ all lengths together contribute $O(\log X)$. The proof combines a two-signed scale separation $\log c\gg (\log b)^2/\log\log b$, a uniform quantitative nonvanishing theorem for formal power series attached to the harmonic asymptotic expansion, a perturbed Bombieri–Pila determinant argument, and an aggregate pair-charging bound $\sum_I\binom{m_I}{2}\ll \log X$ for repeated right intervals.

---

## Introduction and Main Results

Let $H_0=0$ and $H_n=\sum_{i=1}^n 1/i$. For integer tuples $(x,b,c,d)$ satisfying
$$
 0\le x<b<c\le d,
$$
put $L=d-c+1$ and $\delta=H_d-H_{c-1}$. We count full tuples $(x,b,c,d)$ such that
$$
 H_b-H_x+\delta\in\mathbb Z.
$$
Write $N(X)$ for the number of solutions with $b\le X$, $N(X,U)$ for those additionally satisfying $L\le U$, and $N_L(X)$ for those of exact right-interval length $L$. For each right interval $I=[c,d]$, let $m_I$ denote its multiplicity in $N(X)$. All logarithms are natural.

**Main Theorem.** For sufficiently large $X$, uniformly in $U\ge 1$,
$$
\begin{aligned}
 N(X)&\ll (\log X)^2/\log\log X,\\
 \sum_I\binom{m_I}{2}&\ll \log X,\\
 N(X,U)&\ll U\log(2U)\log X.
\end{aligned}
$$
In particular, $N_1(X)\ll \log X$ and $N_L(X)\ll_L \log X$, with no restrictions on the right endpoint $d$, the integer total, or the left start $x$. Under the alternative cutoff $d\le X$, all lengths together contribute $O(\log X)$.

These two logarithmic bounds impose different restrictions: $N(X,U)$ bounds the right-interval length while leaving $d$ unrestricted, whereas the $d\le X$ cutoff bounds the right endpoint while leaving $L$ unrestricted. Neither gives a logarithmic bound for unrestricted $N(X)$ or settles the finiteness question of Erdős and Graham.

**Organization.** Section S establishes scale separation for both signs $H_b-H_x\pm\delta\in\mathbb Z$. Sections 1 and 2 prove the uniform local counting lemma needed for the cutoff on $d$. Sections 3–5 transfer this local bound to interval counts, charge repeated right intervals in aggregate, and bound $N(X,U)$. Section 6 derives the unrestricted-position singleton bound $A(X)\ll \log X$ and the overlapping two-interval corollary. Readers primarily interested in how the $d\le X$ cutoff eliminates the extra multiplicity factor may start at §3. Auxiliary symbols introduced within a section—such as $M,H,S$ in §S; $U,H,R,W$ in §1; $d,M,R,r,W$ in §2; and $M$ in §5—are local to that section unless carried forward explicitly.

---

## S. Two-signed scale separation

Consider the signed equation $H_b-H_x+\sigma\delta\in\mathbb Z$ with $\sigma\in\{+1,-1\}$ and $0\le x<b<c\le d$. Let $D_b=\operatorname{lcm}(1,\ldots,b)$ (with $D_0=1$) and let $Q$ denote the reduced denominator of $H_b-H_x$. For both signs we prove
$$
 \log c\gg (\log b)^2/\log\log b,\qquad L\ll b\log\log b/(\log b)^2.
$$
By comparison, an earlier positive-sign estimate (referenced below) gives $\log d\gg (\log b)^{3/2}/\sqrt{\log\log b}$. Since $L=o(d)$ implies $\log d=\log c+o(1)$, the ratio of the two lower bounds tends to infinity.

We use [Erdős and Niven (1946), Theorem 2](https://www.renyi.hu/~p_erdos/1946-10.pdf#page=2), which states that two distinct nonempty harmonic intervals cannot have equal sums. For overlapping intervals, strict containment is impossible and removing common terms reduces to disjoint intervals.

Related positive-sign results include Nayak's denominator restrictions reported in the [public application](https://itsdavis.com/solved-conjectures/results/erdos-288-harmonic-intervals/) and the [earlier scale bounds](https://github.com/1337isnot1337/solved-conjectures/blob/71c8e3516a0680c4cdb1ab1f55c8a676fa8a2f38/research/erdos-288-harmonic-intervals/scale-separation.md). The argument below treats both signs uniformly.

As $d\to\infty$, we have $L=o(d)$ by the [prime number theorem](https://dlmf.nist.gov/27.12): otherwise a prime sufficiently close to $d$ would occur alone in the right interval and exceed $b$. Setting $M=\operatorname{lcm}(c,\ldots,d)$, we have the divisibility chain
$$
 \binom dL\mid M\mid\operatorname{lcm}(D_{L-1},Q)\mid D_{\max(L-1,b)}. \tag{S1}
$$
Indeed, for each prime power $p^j$, the number of multiples in $[c,d]$ exceeds $\lfloor L/p^j\rfloor$ by either $0$ or $1$, and every excess level is at most the largest power of $p$ dividing an element of $[c,d]$; comparing $p$-adic valuations gives $\binom dL\mid M$. For the second divisibility, if the maximal prime power $p^e$ occurring in $[c,d]$ satisfies $p^e\ge L$, then it occurs at a unique term in $[c,d]$ and therefore survives in the reduced denominator $Q$ of $\delta$ (which equals that of $H_b-H_x$); otherwise $p^e<L$ and $p^e\mid D_{L-1}$.

From (S1) we obtain $L\log(d/L)\le \log D_{\max(L-1,b)}\ll \max(L,b)$. Since $\log(d/L)\to\infty$, it follows that $b\to\infty$, $L=o(b)$, $\delta=o(1)$, and any bounded range of $b$ yields only finitely many tuples. For large $d$ the integer $H_b-H_x+\sigma\delta$ must be positive, because zero in the minus case would yield equal sums on disjoint intervals, contradicting Erdős–Niven. If $x\ge b/2$, integral comparison bounds the left sum by $\log 2$, which is impossible once $|\delta|<1-\log 2$. Hence $x<b/2$.

For each prime $p\in(b/2,b]$, the left interval $(x,b]$ contains only one multiple of $p$, namely $p$ itself, so $v_p(Q)=1$. Since $L<p$ eventually, the right interval $[c,d]$ contains a unique multiple $y_p$ of $p$, with $p^2\nmid y_p$. Multiplying $H_b-H_x+\sigma\delta\in\mathbb Z$ by $p$ and reducing modulo $p$ gives $y_p\equiv -\sigma p\bmod p^2$. Because $y_p>b$, writing $y_p=k_p p^2-\sigma p$ ensures $k_p\ge 1$ for both signs $\sigma=\pm 1$. Setting $B=c-1$, the inequalities $1\le y_p-B\le L=o(b)$ imply
$$
 B\ge b^2/10,\qquad |B/p^2-k_p|\le 5/b,\qquad k_p\in\mathbb Z. \tag{S2}
$$

### A small integer linear combination

Put $t=\log b$. Suppose along an unbounded sequence of solutions that $\log B\le 10^{-4}t^2/\log t$. Choose the least positive integer $r$ such that $F_r=B/b^{r+2}\le b^{-1/2}$; eventually $r\le 10^{-3}t/\log t$. Define $s=\lceil (b^{-1/2}/F_r)^{1/r}\rceil$. Then
$$
 b^{-1/2}\le s^r F_r\le 2^r b^{-1/2},\qquad s\ll b^{1/2},
$$
where the second bound uses (S2) when $r=1$ and $F_{r-1}>b^{-1/2}$ when $r\ge 2$.

Set $M_0=\lceil 100rt\rceil$. Partition the half-band $(b/2,b]$ into residue classes modulo $s$, and subdivide each arithmetic progression into consecutive blocks of at most $M_0$ positions. This produces at most $b/M_0+s$ blocks. Since $(b/2,b]$ contains $(1/2+o(1))b/t$ primes and $s=o(b/M_0)$, the average number of primes per block is at least $(50+o(1))r$. Hence some block contains $2r$ distinct primes $p_i=P_0+s z_i$ with $P_0=\min_i p_i$ and $0\le z_i<M_0$.

We claim that there exist integers $a_i$ whose moments $A_j=\sum_i a_i z_i^j$ satisfy
$$
 A_0=\cdots=A_{r-1}=0,\qquad |A_r|\ge 1,\qquad |a_i|\le M_0^{3r}.
$$
To prove this, set $H=M_0^{2r}$ and map vectors in $\{0,\ldots,H\}^{2r}$ to their first $r$ moments. The number of possible images is at most $(3rH)^r M_0^{r(r-1)/2}<(H+1)^{2r}$, so two distinct vectors collide. Subtracting them yields a nonzero vector with $A_0=\cdots=A_{r-1}=0$ and $|a_i|\le H$. By Vandermonde invertibility, the first nonzero moment occurs at some index $j$ with $r\le j\le 2r-1$. Replacing each $a_i$ by $a_i z_i^{j-r}$ (with $0^0=1$) shifts the first nonzero moment to index $r$ while keeping $|a_i|\le H M_0^{r-1}\le M_0^{3r}$, without appealing to any varying-rank lattice height estimate.

Write $S=\sum_i a_i B/p_i^2$ and set
$$
 S_0=(-1)^r(r+1)B s^r A_r/P_0^{r+2},\qquad \tau=s M_0/P_0.
$$
Since $M_0\le t^3$ eventually and $\tau\ll b^{-1/2}t^3$, expanding $(1+s z_i/P_0)^{-2}$ yields
$$
 b^{-1/2}\le |S_0|\le b^{-1/2}2^{2r+2}(r+1)2r M_0^{4r},\qquad
 \frac{|S-S_0|}{|S_0|}\le 2r M_0^{4r}\sum_{j\ge 1}(1+j)\tau^j=o(1).
$$
Here we used $|A_{r+j}|\le 2r M_0^{4r+j}$ and $M_0^{4r}\le b^{0.012}$. Thus $|S_0|\to 0$ while $|S_0|\ge b^{-1/2}$, and by (S2),
$$
 \left|S-\sum_i a_i k_{p_i}\right|\le 10r M_0^{3r}/b=o(b^{-1/2}).
$$
Consequently the integer $\sum_i a_i k_{p_i}$ has absolute value strictly between $0$ and $1$, a contradiction. This proves $\log c\gg (\log b)^2/\log\log b$. The length bound $L\ll b\log\log b/(\log b)^2$ follows from (S1) since $L<b$ eventually. In particular, $\delta=O_A(b^{-A})$ for every fixed $A>0$.

---

## 1. Quantitative nonvanishing of initial coefficients

Define the formal power series
$$
 S(z)=z/2-\sum_{j\ge 1} B_{2j}z^{2j}/(2j),\qquad
 G(z)=\exp S(z),\qquad g(w)=G(w/D),\qquad U=g'/g,
$$
where $D$ is a positive integer and $U$ is local notation in this section. For a polynomial $P$, let $\|P\|$ denote its largest coefficient in modulus, and for a formal series $f(w)$ write $[f]_n=\max_{0\le i\le n}|[w^i]f|$.

**Lemma 1.** There exist positive integers $A$ and $C$ such that for every integer $D\ge 1$ and every complex polynomial $P$ of bidegree at most $(D,4)$,
$$
 [P(w,g(w))]_{AD}\ \ge\ e^{-CD}\|P\|. \tag{1}
$$

*Proof.* Suppose no constants work for all sufficiently large $D$. Then there exist a strictly increasing sequence of positive integers $D_1<D_2<\cdots$ and, for each $n\ge 1$, a counterexample of norm $1$ at $D=D_n$ with $A=C=n$, whose evaluation has its first $nD_n+1$ coefficients bounded in modulus by $e^{-nD_n}$. Along this sequence, call a family of formal series *moderate* if $[f]_{\lfloor aD\rfloor}\le e^{O_a(D)}$ for every fixed $a>0$, and *negligible* if $[f]_{\lfloor aD\rfloor}\le e^{-cD}$ eventually for every fixed $a,c>0$. Thus the evaluations of the counterexamples are negligible.

Fixed-order differentiation and the substitution $w\mapsto w/(1+\alpha w)$ for bounded $\alpha$ preserve both properties by the binomial expansion. Moderate series form a ring in which negligible series form an ideal. By the [Bernoulli number formula](https://dlmf.nist.gov/25.6.E2), the coefficients of $S(w/D)$ up to degree $aD$ satisfy $|[w^j]S(w/D)|\le C_a^j$ for $j\ge 1$. Exponentiating the degree-$\lfloor aD\rfloor$ truncation on a sufficiently small fixed circle and applying Cauchy's estimate shows that $g$, $g^{-1}$, $U$, and all fixed-order derivatives of $U$ are moderate.

We repeatedly use the following polynomial grid observation. On a bounded real grid with consecutive spacing at least $\kappa/d_0$, a nonzero polynomial $p$ of degree at most $d_0$ can satisfy $|p(u)|<e^{-C_0 d_0}\|p\|$ at most $d_0$ times, provided $C_0$ is chosen sufficiently large in terms of the ambient interval and $\kappa$. Indeed, Lagrange interpolation at $d_0+1$ such points (in sorted order) has denominators of modulus at least $(\kappa/d_0)^{d_0} i!(d_0-i)!$ and numerator coefficients growing at most exponentially in $d_0$, contradicting $\|p\|$. In particular, for a fixed number of polynomials of degree $O(D)$, choosing a grid of spacing $\asymp 1/D$ with more points than the sum of their degrees produces a common good point, showing that the norm of their product is at least $e^{-O(D)}$ times the product of their norms.

### 1.1. The logarithmic derivative

For a fixed integer $h\ge 0$, let $Y_i$ represent $U^{(i)}$ for $0\le i\le h$. We claim that if a polynomial $P(w,Y)$ of $w$-degree $O(D)$ and bounded total $Y$-degree has moderate coefficient polynomials and negligible evaluation at $Y_i=U^{(i)}$, then **every** coefficient polynomial of $P$ is negligible.

Suppose not. Fix $h$ and the total $Y$-degree bound. Consider all violations (on any infinite subsequence of $(D_n)$) for which there exists a constant $q$ (uniform along the subsequence, though possibly varying between competitors) bounding the $w$-degree by $qD$. After removing negligible terms from any competitor, minimize the leading monomial $Y^\alpha$ in graded lexicographic order with $Y_h>\cdots>Y_0$. Because only finitely many monomials meet the degree bound, this minimum exists. Passing to a further subsequence, the leading coefficient $c(w)$ of $Y^\alpha$ has norm $\|c\|\ge e^{-O(D)}$ (a polynomial of degree $O(D)$ is negligible if and only if its norm decays faster than every $e^{-cD}$). Put $m=|\alpha|\ge 1$ and $l=\max\{i:\alpha_i>0\}$; degree zero cannot violate the claim.

Fix a positive integer $q$ with $d_0=qD$ bounding the $w$-degree of $P$. Set $J=4d_0$, $H=1+Jw/D$, and $t=w/H$. The harmonic shift yields the formal identities
$$
\begin{aligned}
 S(t/D)&=S(w/D)+\sum_{\nu=1}^J\frac{w}{D+\nu w}-\log H,\\
 U(t)&=H^2(U+E),\qquad
 E=\frac{1}{D}\sum_{\nu=1}^J(1+\nu w/D)^{-2}-\frac{J}{DH}.
\end{aligned}
$$
To verify the first identity, equate the asymptotic coefficients of $H_{n+J}-H_n$ at each fixed integer $J$ with $w/D=1/n$, then specialize to $J=4d_0$; no uniformity in $J$ is required. Formal differentiation gives the second identity. Since $\partial_t=H^2\partial_w$, the induced triangular substitution on $Y_j(t)$ takes the form
$$
 Y_j^*=\sum_{i\le j}C_{ji}(w)(Y_i+E^{(i)}),\qquad C_{jj}=H^{2j+2},
$$
where the polynomials $C_{ji}(w)$ have bounded degree and bounded norm since $J/D=4q$.

Put
$$
 R=\prod_{\nu=1}^J(1+\nu w/D),\qquad W=(h+2)m,\qquad
 \widetilde c=H^{d_0}c(t),\qquad \Lambda=\widetilde c H^{\sum_j(2j+2)\alpha_j}.
$$
Then $P^*=R^W H^{d_0}P(t,Y^*)$ is a polynomial: $H^{d_0}$ clears the denominators in the $w$-coefficients, and each translated variable $Y_j^*$ has poles of order at most $h+2$ at the roots of $R$. Its coefficient polynomials have degree $O(D)$ and norm $e^{O(D)}$, as seen by expanding into boundedly many products of shifts with polynomially many summands and $O(D)$ bounded linear factors per summand. The leading monomial $Y^\alpha$ cancels in
$$
 P^\flat=c P^*-R^W\Lambda P.
$$
By the substitution rule, the evaluation of $P^\flat$ remains negligible. If any coefficient of $P^\flat$ were non-negligible, discarding negligible terms and passing to a subsequence where the new leading coefficient has norm at least $e^{-C'D}$ would yield a valid competitor with strictly smaller leading monomial, contradicting minimality. Hence every coefficient polynomial of $P^\flat$ is negligible.

Consider the $2d_0+1$ poles $u=-D/\nu$ for $d_0\le\nu\le 3d_0$. They have consecutive spacing at least $1/(9q d_0)$ and satisfy $|H(u)|\ge 1/3$. Both $c$ and $\widetilde c$ have degree at most $d_0$ and norm at least $e^{-O(D)}$, since the inverse substitution (with $-J$) changes norms by at most $e^{O(D)}$. By the grid observation, there is a common good point $u=-D/\nu$ for $c$ and $\widetilde c$.

Extract the Taylor coefficient of order $W-l-2$ at $u$ from the coefficient of $Y^{\alpha-e_l}$ in $P^\flat$. Before multiplying by $R^W$, any term of $Y$-degree $m-1$ contributing to $Y^{\alpha-e_l}$ is regular at $u$. Terms of $Y$-degree $m$ require exactly one shift, and none contain a variable above $Y_l$. Producing a pole of order $l+2$ therefore requires replacing one factor of $Y_l$ by the diagonal factor times $E^{(l)}$. After removing that factor of $Y_l$, every smaller monomial containing $Y_l$ remains strictly smaller in lexicographic order, and triangular substitutions can only lower the monomial further. Thus only the leading monomial $Y^\alpha$ contributes at order $W-l-2$.

Explicitly, write $R=(\nu/D)(w-u)R_\nu$. The polar part of $E^{(l)}$ at $u$ is
$$
 (-1)^l(l+1)!D^{-1}(\nu/D)^{-2}(w-u)^{-l-2}.
$$
The contributing term is $\alpha_l c\Lambda R^W E^{(l)}$, while the subtracted term $-R^W\Lambda P$ vanishes to order at least $W$ at $u$. Because $W-l-2\ge h-l\ge 0$, only the values of the regular factors at $u$ enter at order $W-l-2$ (including when $W-l-2=0$). Using $|R_\nu(u)|=\prod_{i\ne\nu,\,1\le i\le J}|1-i/\nu|$, the modulus of this Taylor coefficient is
$$
 \frac{(l+1)!\alpha_l}{D}|c(u)\Lambda(u)|
 \left(\frac{\nu}{D}\right)^{W-2}
 \left(\frac{(\nu-1)!(J-\nu)!}{\nu^{J-1}}\right)^W
 \ \ge\ e^{-O(D)},
$$
since the final parenthesized factor is at least $(J-1)!/(2J)^{J-1}$. Shifting Taylor centers by a bounded point $u$ in degree $O(D)$ changes norms by at most $e^{O(D)}$, contradicting the negligibility of the coefficient of $Y^{\alpha-e_l}$ in $P^\flat$. This proves the claim.

### 1.2. Returning to the exponential

Write the normalized relation as $\sum_{j=0}^4 a_j g^j$. Passing finitely many times to subsequences and discarding negligible coefficients leaves a nonempty index set $I\subseteq\{0,1,2,3,4\}$ on which $\|a_j\|\ge e^{-O(D)}$ for every $j\in I$. Put $r=|I|$, order $I$ increasingly, and form the $r\times r$ matrix
$$
 M_{v,j}=(\partial_w+jY_0)^v a_j,\qquad 0\le v<r,\quad j\in I,\qquad \partial_w Y_i=Y_{i+1}.
$$
If $r=1$, multiplying by $g^{-j}$ shows immediately that $a_j$ is negligible, a contradiction. In general, the coefficient of $Y_0^v$ in row $v$ is $j^v a_j$ (with $0^0=1$ for $v=0$), and taking any derivative instead of multiplying by $jY_0$ strictly reduces the attainable total $Y$-degree. After evaluation at $Y_i=U^{(i)}$, the vector $M(g^j)_{j\in I}$ has negligible entries by repeated differentiation of $\sum_{j\in I} a_j g^j$. Multiplying by the adjugate of $M$ and by $g^{-j}$ shows that the evaluated determinant $\det M$ is negligible. Applying §1.1 (with $h=4$) implies that every coefficient polynomial of $\det M$ is negligible. However, the coefficient of $Y_0^{r(r-1)/2}$ in the formal determinant is
$$
 \prod_{j\in I} a_j \prod_{i<j,\ i,j\in I}(j-i),
$$
which is not negligible by the product norm observation. This contradiction proves (1) for all sufficiently large $D$.

Finally, an exact nonzero relation $P(w,G(w/D_0))=0$ at a fixed $D_0\ge 1$ would produce one at arbitrarily large $D$ via $w\mapsto (D_0/D)w$, which is already impossible. Hence for each remaining small $D$, some finite truncation map is injective by finite dimensionality, and compactness of the unit sphere allows enlarging $A$ and $C$ to cover all $D\ge 1$. $\square$

*(See the companion note [effective-constants.md](effective-constants.md) for a completely constructive proof of Lemma 1 valid for all $D\ge 1$ without contradiction or compactness.)*

---

## 2. Near-integers in a logarithmic block

**Lemma 2 (Local lemma).** There is an absolute constant $P_0>0$ such that for sufficiently large $T$, the number of integer triples $(u,n,k)$ satisfying
$$
 T\le \log n<2T,\qquad 0\le u<n,\qquad k\ge 1,\qquad
 |H_n-H_u-k|\le e^{-P_0 T}
$$
is $O(T^2/\log T)$. Moreover, if $u\ge e^Z$ with $1.5\log T\le Z\le 2T$, then even the weaker tolerance $e^{-P_0 T/2}$ yields at most $O(T^2/Z)$ triples.

*Proof.* Fix $A,C$ from Lemma 1, choose an integer $a>2A+10$, and set $P_0=10^6 a$ once and for all. All implied constants below are uniform in $T,k,V,D$ once $A,C,a,P_0$ are fixed.

We first work with the larger tolerance $e^{-P_0 T/2}$. Since $H_n\le 1+2T$, it suffices to consider $1\le k\le 3T$. Fix $k$ and a window $V\le u<V^{1.01}$ with $\ell=\log V\in[1.5\log T,2T]$. Introduce the local parameters
$$
\begin{gathered}
 d=\lceil 200(1+k/\ell)\rceil,\quad D=d+3,\quad M=aD,\quad K=10M,\\
 R=\log(V/D),\quad r=D/V,\quad w=D/u,\quad
 \lambda=e^{-k},\quad W=n/(e^k u),
\end{gathered}
$$
where $d$ is a dimension. Since $D\le 204+200k/\ell\le 204+400T/\log T$, we have uniformly for large $T$ that $D\le T$, $R\ge \ell/3$, $D\ell\le 1100T$, and $KR\le 11000 aT$.

### 2.1. A truncation of growing order

Let $F_\lambda(z)$ with $F_\lambda(0)=1$ be the unique formal power series solving
$$
 F_\lambda(z)\,G(\lambda z/F_\lambda(z))=G(z),
$$
and let $U_K(w)$ be the degree-$K$ truncation of $F_\lambda(w/D)$. We claim that
$$
 \|U_K\|\le e^{O(D)},\qquad
 [F_\lambda(w/D)-g(w)]_K\le e^{-k+O(D)},\qquad
 W=U_K(w)+O(e^{O(D)}r^K). \tag{2}
$$

To verify uniformity in $K$ and $D$, let $S_K$ be the degree-$K$ truncation of $S$. Using $H_n-\gamma=\psi(n)+1/n$ (which fixes the positive sign of the linear term), the [digamma formula](https://dlmf.nist.gov/5.4.E14), [asymptotic expansion](https://dlmf.nist.gov/5.11.E2), and [positive-real remainder bound](https://dlmf.nist.gov/5.11#ii) give
$$
 |H_n-\gamma-\log n-S_K(1/n)|\le
 \frac{|B_\nu|}{\nu n^\nu}\le (C_1 K/n)^\nu,\qquad \nu=2\lfloor K/2\rfloor+2.
$$
Fix a sufficiently small absolute constant $c_0>0$. On $|z|\le 8c_0/K$, bounding the degree-$j$ terms by $(8C_2 c_0)^j$ via the Bernoulli formula and summing with weights $1+j$ yields $|S_K(z)|+|z S_K'(z)|<1/20$ uniformly. Hence for $|z|\le 2c_0/K$, $|\lambda|\le 2$, and $|v-1|\le 1/2$, the map
$$
 v\longmapsto \exp\!\big(S_K(z)-S_K(\lambda z/v)\big)
$$
preserves the disk $|v-1|\le 1/2$ (displacement at most $e^{1/10}-1$) and has derivative of modulus at most $2e^{1/10}/20<1/2$. Iteration from $v=1$ produces a holomorphic fixed point whose Taylor series agrees with $F_\lambda(z)$ through degree $K$. In the rescaled variable $w=Dz$, this disk has fixed radius $\rho=c_0/(5a)$ because $K=10aD$. Eventually $r\le T^{-1/2}<\rho/2$, so the Taylor tail beyond degree $K$ is at most $3(r/\rho)^{K+1}$. Applying Schwarz's lemma in the parameter disk $|\lambda|\le 2$ bounds the difference between the fixed points at $\lambda$ and $0$ by $O(|\lambda|)$. Cauchy's estimates on $|w|=\rho$, combined with $F_0=G$, then establish the first two bounds in (2).

At our real points $(u,n)$, integral comparison gives $|\log W|\le 1/u+e^{-P_0 T/2}$. Substituting $1/n=\lambda/(uW)$ and the two real asymptotic remainders above—both $O(e^{O(D)}r^K)$ since $n>u\ge V$ and $K/D=10a$ is fixed—together with the original tolerance (absorbed because $KR\le 11000 aT$) shows that $W$ is a fixed point of the contraction up to $O(e^{O(D)}r^K)$. Contraction and the geometric Taylor tail on $|w|\le\rho$ then give the third bound in (2).

### 2.2. Five groups of integer columns

Following the [Bombieri–Pila determinant method](https://people.maths.ox.ac.uk/pila/Ovals.pdf#page=1) for perturbed curves, suppose the window contains at least $M$ solutions. On any $5d$ of them, form the integer determinant $\Delta$ with columns $u^i n^j$ for $0\le i<d$ and $0\le j\le 4$. Dividing each row by $u^D$ and each column by $e^{jk}$ converts entries into $D^{-s} w^s W^j$, where $s=D-i-j\ge 0$ satisfies $\sum s = 5dD/2$. Expand $W^j$ via (2). In any nonzero determinant term, the polynomial columns must contribute distinct powers of $w$; if $h$ columns pick up error terms, the total power of $r$ is at least $hK+\binom{5d-h}{2}\ge \binom{5d}{2}$. Coefficients, summands, and permutations contribute at most $e^{O(d^2)}$, because each column uses $O(D)$ powers with coefficients bounded by $e^{O(D)}$. Therefore, if $\Delta\ne 0$,
$$
 0\le \log|\Delta|\le 10dk+5dD(1.01)\ell-\tfrac{5}{2}dD\log D-\binom{5d}{2}R+O(d^2).
$$
Substitute $\log D=\ell-R$ and divide by $5d^2\ell$. The right-hand side becomes
$$
 \frac{2k}{d\ell}+0.51(1+3/d)-(2-2/d)R/\ell+o(1)
 \le 0.01+0.51(1+3/200)-(2-2/200)/3+o(1)<0.
$$
Thus every $5d\times 5d$ minor vanishes. Since the column monomials in $(w,W)$ are distinct, a single nonzero polynomial $P(w,W)$ of bidegree at most $(D,4)$ vanishes at **all** points of the window. Normalize $\|P\|=1$.

### 2.3. Recovering coefficients from the nodes

For each fixed $u$ and $k$, harmonic spacing (at least $e^{-2T}$) allows at most one $n$. Choose $M$ distinct nodes $w_i=D/u_i$ in the window; their pairwise separation is at least $V^{-2.02}$. Divide $Q(w)=P(w,U_K(w))$ by $\Omega(w)=\prod_{i=1}^M (w-w_i)$, writing $Q=S_0\Omega+I$ with $\deg I<M$. Since $|Q(w_i)|\le e^{O(D)-KR}$ by (2), Lagrange interpolation gives
$$
 \|I\|\le \exp(O(D)-KR+2.02 M\ell)\le \exp(O(D)-3MR).
$$
On the circle $|w|=2$, we have $|\Omega|\ge 1$ and $|Q|+|I|\le e^{O(D)}$ by the degree and coefficient bounds, hence $\|S_0\|\le e^{O(D)}$. Because $|[w^j]\Omega|\le \binom{M}{j}r^{M-j}$ and $AD<M/2$, it follows that
$$
 [P(w,F_\lambda(w/D))]_{AD}\le \exp(O(D)-MR/2). \tag{3}
$$

Suppose failing windows occur for arbitrarily large $T$, and pass to a subsequence. If $D\to\infty$, then $k/D\to\infty$ by the definition of $d$ and $\ell\to\infty$; replacing $F_\lambda(w/D)$ by $g(w)$ in (3) changes coefficients by at most $\exp(-k+O(D))$ by (2), contradicting Lemma 1.

Otherwise $D$ remains bounded, so pass to a subsequence with $D$ fixed. By the recursion
$$
 F_\lambda(z)=G(z)-\sum_{j\ge 1} G_j \lambda^j z^j F_\lambda(z)^{1-j},\qquad G_j=[z^j]G(z),
$$
the linear map sending $P$ to the coefficients of $P(w,F_\lambda(w/D))$ through degree $AD$ has matrix entries in $\mathbb Q[\lambda]$. By Lemma 1, some full-column minor is a polynomial in $\mathbb Q[\lambda]$ that is nonzero at $\lambda=0$. For every integer $k\ge 1$, the number $e^{-k}$ is transcendental by [Hermite's theorem](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/Strategy.pdf#page=1), so this minor never vanishes on $\{0\}\cup\{e^{-k}:k\ge 1\}$. Compactness of $\{0\}\cup\{e^{-k}:k\ge 1\}$ and the norm-one sphere therefore supplies a uniform positive lower bound on $[P(w,F_\lambda(w/D))]_{AD}$, again contradicting (3). (Excluding $k=0$ is essential since $F_1=1$.)

### 2.4. Summation and small starts

Each window contains fewer than $M\ll 1+k/\ell$ solutions. Summing over $\ell=Z,1.01Z,\ldots$ up to $2T$ and over $1\le k\le 3T$, the sum of $1/\ell$ is $O(1/Z)$ and the number of windows is $O(1+\log(2T/Z))=O(T/Z)$ (including $Z=2T$), yielding $O(T^2/Z)$ solutions in total. Taking $Z=T$ shows in particular that the number of endpoint pairs $(u,n)$ with **both** $u,n$ in the block $[e^T,e^{2T})$ and $H_n-H_u$ within $e^{-P_0 T/2}$ of a positive integer is $O(T)$.

For small starts $u<T^{3/2}$, return to the smaller tolerance $e^{-P_0 T}$. For each fixed $u$, list all valid $n$ in increasing order. The first entry per $u$ contributes at most $O(T^{3/2})$. Subtracting the equations for any consecutive pair $(n,n')$ produces one of the $O(T)$ large-endpoint pairs just bounded (with positive integer difference, since harmonic spacing exceeds twice the error). Given the smaller endpoint $n$ of such a pair, there are $O(\log T)$ possible values of the original integer $k$ (since $H_u=O(\log T)$), and at most one $u$ per $k$ by harmonic spacing. Hence the additional contribution is $O(T\log T)$. Both $O(T^{3/2})$ and $O(T\log T)$ are $O(T^2/\log T)$, completing the proof of Lemma 2. $\square$

---

## 3. Transferring the local count to intervals

Allow either sign $H_b-H_x+\sigma\delta\in\mathbb Z$ with $\sigma\in\{+1,-1\}$. By §S, for either sign the integer total is positive for large $b$, bounded ranges of $b$ produce only finitely many solutions, and
$$
 \log c\gg (\log b)^2/\log\log b,\qquad \delta=O_A(b^{-A})\quad\text{for every fixed }A>0.
$$
Taking $A>P_0$ ensures that the tolerance of Lemma 2 holds eventually. Moreover, once $\delta<1/2$, each left pair $(x,b)$ admits at most one completion across both signs: the nearest integer determines both $\sigma$ and $\delta$, and [Erdős–Niven, Theorem 2](https://www.renyi.hu/~p_erdos/1946-10.pdf#page=2) uniquely determines the interval $[c,d]$.

Summing Lemma 2 over dyadic blocks $T$ up to $\log X$ gives $O((\log X)^2/\log\log X)$ solutions with $b\le X$, even for both signs combined. Under the alternative cutoff $d\le X$, the scale separation bound yields $\log b\ll \sqrt{\log X\log\log X}$; substituting $T_{\max}\asymp \sqrt{\log X\log\log X}$ into the block sum $O(T_{\max}^2/\log T_{\max})$ gives $O(\log X)$ solutions across all lengths and both signs.

We record two further consequences needed below:

- **Fixed left start $x$.** In a sufficiently large dyadic block, any two distinct solutions with the same $x$ have distinct $b$, and subtracting their equations yields a harmonic difference within $2e^{-P_0 T}$ of a positive integer. Distinct unordered pairs give distinct endpoint pairs, so §2.4 with $Z=T$ bounds $\binom{m}{2}\ll T$ for the $m$ solutions in the block. Summing $O(\sqrt{T})$ over dyadic blocks gives $O(\sqrt{\log X})$ solutions with fixed $x$.
- **Fixed total $k\ge 1$.** Integral comparison gives $x=(e^{-k}+o(1))b$ for large $b$, so $\log x\ge T/2$ once $T$ is large in terms of $k$ (bounded $b$ contributes $O_k(1)$ by §S). In each remaining dyadic block, taking $Z=T/2$ requires only $O(1)$ windows $\ell\in[T/2,2T]$, each containing fewer than $M\ll 1+k/\ell=O(1)$ points by §2.3. Summing over $O(\log\log X)$ dyadic blocks gives $O_k(\log\log X)$ solutions across all lengths.

---

## 4. Charging repeated right intervals

Return to positive-sign solutions ($\sigma=+1$). If two distinct left intervals share the same right interval $I$, subtracting their equations gives an integral difference between the two left harmonic sums. Cancel their intersection.

When two nonempty pieces remain, they are disjoint intervals $(s,t]$ and $(u,v]$ with $s<t\le u<v\le X$ whose harmonic sums have an integral sum or difference. Each such pair can arise from at most three unordered configurations of original left intervals:

| Arrangement of original left intervals | Original unordered left intervals | Resulting relation |
|---|---|---|
| Disjoint (including adjacent) | $(s,t],(u,v]$ | difference |
| Proper crossing ($t<u$) | $(s,u],(t,v]$ | difference |
| Strict nesting ($t<u$) | $(s,v],(t,u]$ | sum |

By §3, each left interval admits uniformly boundedly many right-interval completions (including the bounded exceptional range). Because the rightmost endpoint satisfies $v\le X$, the signed count for $d\le X$ from §3 charges all such pairs at a total cost of $O(\log X)$, even though the shared right interval $I$ itself has no upper cutoff.

If only one nonempty piece remains, its harmonic sum is itself an integer. Every nonempty integer interval contains a unique element of maximal $2$-adic valuation (between any two tied multiples of $2^v$ lies a multiple of $2^{v+1}$). If that maximal valuation is positive, the harmonic sum has even reduced denominator and cannot be an integer. If it is zero, the interval is a single odd integer, so only the singleton $(0,1]$ gives an integer sum. Since $b_1\ge 1$, the piece $(0,1]$ can only appear at the left endpoint, forcing the two original left intervals to be $(0,b]$ and $(1,b]$. These pairs are bounded by the fixed-$x$ count at $x=0$, which is $O(\sqrt{\log X})$.

Combining both cases establishes
$$
 \sum_I\binom{m_I}{2}\ll \log X,\qquad
 0\le N(X)-\#\{I:m_I\ge 1\}\le \sum_I\binom{m_I}{2}.
$$
Charging the sum over identical right intervals in aggregate avoids the $\log\log X$ loss incurred by bounding the worst-case multiplicity alone.

---

## 5. Distinct representatives for bounded length $L\le U$

Fix a small absolute constant $\eta\in(0,1/2)$ to be chosen shortly. Discard all solutions with $b\le \max(U^3,B_0(\eta))$, where $B_0(\eta)$ is a sufficiently large constant independent of $U$ and $X$; by §3 this discards $O(1+\log^2(2U))$ solutions, which is absorbed into $O(U\log(2U)\log X)$. Solutions with $x\ge \sqrt{b}$ contribute $O(\log X)$ by Lemma 2 with $Z=T/2$ summed over dyadic blocks. Among the remaining solutions, retain one representative per distinct right interval; by §4 all removed duplicates cost $O(\log X)$ in aggregate.

On the remaining range we have $x<\sqrt{b}<b/2$, so every prime $p\in(b/2,b]$ divides the reduced denominator $Q$ of $H_b-H_x$, as in §S. Writing $\theta(t)=\sum_{p\le t}\log p$ and bounding $Q$ by the product of the right denominators gives
$$
 L\log d\ \ge\ \log Q\ \ge\ \theta(b)-\theta(b/2)=(1/2+o(1))b.
$$
Hence $d\ge \exp((1/2-o(1))b/U)$. Since $U<b^{1/3}$, we have $\log U=o(b/U)$ uniformly, $c=d-L+1\ge d/2$ eventually, and
$$
 0<\delta\le 2U/d\le \exp(-b/(3U)).
$$
The same upper bound with $b$ on the right applies to any subsequent representative with $b'\ge b$.

Set $h_0=\eta b/(U\log(2U))$ and $h=\lfloor h_0\rfloor$. Uniformly $h_0/\sqrt{2b}\gg \eta b^{1/6}/\log b$, so $\sqrt{2b}\le h\le b$ for $b>B_0(\eta)$. Suppose a second representative occurs with $b\le b'\le b+h$. Then both $x,x'<\sqrt{b'}\le \sqrt{2b}\le h$. Put $M=\operatorname{lcm}(b+1,\ldots,b+h)$. Since every positive integer up to $h$ has a multiple in $(b,b+h]$, we have $D_h\mid M$. The denominators arising from the upper-endpoint difference $(b,b']$ also divide $M$, so subtracting the two equations yields $M(\delta-\delta')\in\mathbb Z$.

At every prime-power level $p^e>h$ dividing $M$, the numerator block $(b,b+h]$ of $\binom{b+h}{h}$ contains a multiple of $p^e$ while $h!$ contains none; lower prime-power levels contribute nonnegatively to $v_p(D_h\binom{b+h}{h})$. Hence $M\mid D_h\binom{b+h}{h}$. Using $\binom{b+h}{h}\le (e(b+h)/h)^h$ and choosing $C_0$ so that $\log D_h\le C_0 h$, we obtain
$$
 \log M\le (C_0+1)h+h\log(1+b/h).
$$
Since $t\mapsto (C_0+1)t+t\log(1+b/t)$ is increasing for $t>0$, evaluating at $h_0\ge h$ gives
$$
 \frac{\log M}{b/U}\le
 \frac{\eta}{\log(2U)}\Big(C_0+1+\log\big(1+U\log(2U)/\eta\big)\Big)
 \le C_1\eta(1+\log(1/\eta)),
$$
where $C_1$ is absolute because $\log(2U)\ge \log 2$ and $\log(1+U\log(2U)/\eta)\le 2\log(2U)+\log(1/\eta)$. Fix $\eta\in(0,1/2)$ so that $C_1\eta(1+\log(1/\eta))<1/4$, and then fix $B_0(\eta)$. By positivity of $\delta$ and $\delta'$,
$$
 |M(\delta-\delta')|\le M\max(\delta,\delta')<\exp(-b/(12U))<1.
$$
Thus the integer $M(\delta-\delta')$ vanishes, so $\delta=\delta'$. By Erdős–Niven the two right intervals coincide, contradicting our choice of distinct representatives.

Consequently the next representative satisfies $b'\ge b+\lfloor h_0\rfloor+1>b+h_0=b\big(1+\eta/(U\log(2U))\big)$. The number of representatives with $b\le X$ is therefore at most
$$
 1+\frac{\log X}{\log\big(1+\eta/(U\log(2U))\big)}\ll U\log(2U)\log X.
$$
Setting $U=L$ gives $N_L(X)\ll_L \log X$ for every fixed length $L$. $\square$

---

## 6. The singleton variant and overlapping intervals

The [singleton variant of Erdős Problem #288](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/288.lean) places no restriction on the position of the extra unit fraction. Define
$$
 A(X)=\#\{(a,b,m):1\le a\le b\le X,\ m\ge 1,\ H_b-H_{a-1}+1/m\in\mathbb Z\},
$$
with no upper cutoff on $m$. The range $m>b$ is precisely $N_1(X)$. When $m=1$, the interval sum $H_b-H_{a-1}$ is itself an integer, forcing $a=b=1$ by §4. When $2\le m\le b$, we must have $H_b-H_{a-1}\ge 1/2$, whence $a-1\le e^{-1/2}b$ by integral comparison (including $a=1$). For sufficiently large $b$, the prime number theorem supplies a prime $p\in(0.7b,b]$ distinct from $m$. Because $m\le b$, this prime divides exactly one denominator in $H_b-H_{a-1}+1/m$, contradicting integrality. Hence
$$
 A(X)=N_1(X)+O(1)\ll \log X.
$$
In particular, the set of integers $b$ admitting any singleton solution has natural density zero (bounded by $O(\log X/X)$). Finiteness of the singleton variant would correspond to $A(X)=O(1)$, which remains open.

The same prime-obstruction argument applies to the unrestricted two-interval problem with **both** right endpoints at most $X$: overlapping intervals contribute only $O(1)$. Indeed, if the union of two overlapping intervals is $[r,s]$, each reciprocal in $[r,s]$ is counted once or twice in the sum, so the harmonic sum of $[r,s]$ is at least $1/2$, giving $r-1\le e^{-1/2}s$. For large $s$, any prime $p\in(0.7s,s]$ appears once or twice in the combined sum and cannot cancel modulo $p$ because $p$ is odd. The disjoint count from §3 therefore suffices (up to a factor of $2$ for ordered intervals), without invoking the finer overlap classification attributed to Nayak in the [public application](https://itsdavis.com/solved-conjectures/results/erdos-288-harmonic-intervals/).

---

## Notes on context, verification, and attribution

**Literature context.** The earlier scale-separation comparison in §S refers to disjoint positive-sign solutions in the project of OpenAI Codex and [Cinna Davis](https://itsdavis.com/), including its [proof for a growing range of totals](https://itsdavis.com/solved-conjectures/results/erdos-288-harmonic-intervals/proof/) and [credits](https://itsdavis.com/solved-conjectures/results/erdos-288-harmonic-intervals/audit/); their finiteness statement for fixed totals is stronger in that regime and is not used here. The attribution of overlap and divisor restrictions to Nayak follows that source. For singleton denominator forcing and the odd-prime square congruence, see [R. Zeraoulia, Lemmas 1–2, eq. (4)](https://doi.org/10.13140/RG.2.2.10862.47684/1). For earlier work on cancellation and length bounds, see [GPT-6.2 Sol and Meta Muse, prompted by Dennis Canter](https://github.com/dcanter64/erdos-288/blob/main/RESULTS-2026-11-20.md). Throughout we use the prime number theorem with partial summation, giving $\theta(t)\sim t$ and $\log D_n=\sum_{j\ge 1}\theta(n^{1/j})\sim n$.

**Effective constants and Lean 4 verification.** As written above, Lemma 1 and §2.3 use contradiction and compactness, yielding ineffective implied constants; the companion note [effective-constants.md](effective-constants.md) replaces both arguments by a constructive 1001-step induction, a 5-step gap ladder, Rosser–Schoenfeld prime bounds, and Mahler's transcendence measure for $e$, rendering all counting constants effectively computable (while finiteness remains open). In addition, 32 core arithmetic, combinatorial, and analytic lemmas from §S and §1–§6 have been formally verified in Lean 4 with zero `sorry` and standard axioms only (see `lean/Erdos288/R1Core.lean`, `lean/Erdos288/R1AnalyticCore.lean`, and `lean/R1CoreAxiomCheck.lean`), accompanied by finite exact-arithmetic diagnostics in `diagnostics/independent_checks.py`. The full asymptotic theorems above remain manuscript proofs.

**Development and status.** This is an unrefereed preprint by Yuan Ao. AI systems—specifically **Gemini 4 Neon** (Antigravity), **GPT-6.3 Astra** (Codex), and **DeepSeek V4.1 Flash (1214)** (`dsh`)—assisted with proof drafting, independent verification passes, the half-interval streamlining in §5, and Lean 4 formalization.
