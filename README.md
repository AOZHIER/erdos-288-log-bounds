# Harmonic Intervals, Singleton Complete Classification, and Multi-Endpoint Counts (Erdős Problem #288)

**Authors (alphabetical by surname):** **Qikai Gao (高祺凯)** and **Ao Yuan (袁奥)**  
**Affiliation:** China University of Mining and Technology, Tongshan District, Xuzhou, Jiangsu 221116, China (中国矿业大学，江苏省徐州市铜山区 221116，中国)  
**Current Release:** `v0.5.0` (25 December 2026, `2026-12-25T13:00:20Z`) · **Version DOI:** [`10.5281/zenodo.25630013`](https://doi.org/10.5281/zenodo.25630013) · **Concept DOI (all versions):** [`10.5281/zenodo.25368935`](https://doi.org/10.5281/zenodo.25368935) · [Timestamp Receipt](logs/v0.5.0_zenodo_timestamp_receipt.txt)  
**Prior Zenodo Archives:** [`v0.4.0` (`10.5281/zenodo.25619559`)](https://doi.org/10.5281/zenodo.25619559) · [`v0.3.1` (`10.5281/zenodo.25552148`)](https://doi.org/10.5281/zenodo.25552148) · [`v0.3.0` (`10.5281/zenodo.25532621`)](https://doi.org/10.5281/zenodo.25532621) · [`v0.2.0-preprint` (`10.5281/zenodo.25405572`)](https://doi.org/10.5281/zenodo.25405572) · [`v0.1.0-preprint` (`10.5281/zenodo.25368936`)](https://doi.org/10.5281/zenodo.25368936)

---

## New in `v0.5.0` (25 December 2026): Streamlined Proofs, $\kappa_* < 0.980$, Explicit Bound $b < 10{,}000{,}000$, and Bilingual Journal PDFs

Building on `v0.4.0`, **`v0.5.0`** substantially simplifies every analytic and elementary step of the proof while simultaneously tightening all main quantitative bounds, and provides matching publication-ready English and Chinese LaTeX sources and vector PDFs:
- English manuscript: [`manuscript/singleton-complete-classification.tex`](manuscript/singleton-complete-classification.tex) · [`manuscript/Erdos288_Singleton_Complete_EN.pdf`](manuscript/Erdos288_Singleton_Complete_EN.pdf)
- Chinese manuscript: [`manuscript/singleton-complete-classification-zh.tex`](manuscript/singleton-complete-classification-zh.tex) · [`manuscript/Erdos288_Singleton_Complete_ZH.pdf`](manuscript/Erdos288_Singleton_Complete_ZH.pdf)
- Zero-floating-point exact verifier: [`diagnostics/verify_e288_singleton_complete.py`](diagnostics/verify_e288_singleton_complete.py) (replay log [`logs/singleton_complete_verification_v0.5.0_20261225.log`](logs/singleton_complete_verification_v0.5.0_20261225.log), `PASS_TIER_3` in < 2 seconds)

### Main Theorems in `v0.5.0`

1. **Theorem 1.1 (Uniform Exponential Separation):** With $\alpha_* := 2 - t_* = (31 - \sqrt{541})/10$, $\lambda_Q = \log\frac{7^7(6-\alpha_*)^6}{3^3(1-\alpha_*)(7-\alpha_*)^7(3-\alpha_*)^3} = 6.53321530\dots$, and $\lambda_I = -0.32634677\dots$, we obtain
   $$
   \kappa_* := \frac{\lambda_Q - \lambda_I}{7} = 0.97993744\dots < 0.980.
   $$
   Asymptotically, $\|H_b - H_x\| > \exp(-\kappa b)$ for every $\kappa > \kappa_*$ uniformly in $0 \le x < b$. **Unconditionally and explicitly**, for every integer $b \ge 10{,}000{,}000$ and every $0 \le x < b$,
   $$
   \|H_b - H_x\| > \exp(-0.980\, b).
   $$
2. **Corollary 1.2 (Exponential Rational-Target Separation):** For $0 \le x \le 3\lfloor b/7\rfloor$, $|H_b - H_x - m/q| > \exp(-\kappa b)$ holds asymptotically up to $1 \le q \le \exp(0.01709\,b)$, and explicitly for all $b \ge 10{,}000{,}000$ and $1 \le q \le \exp(0.0014\, b)$ with $\kappa = 0.980$.
3. **Theorem 1.3 (Effective Finiteness, Both Signs & Bounded Numerators):** Every integer triple $(x,b,c)$ ($0\le x < b$, $c\ge 1$) satisfying $H_b - H_x + 1/c \in \mathbb{Z}$, or ($H_b - H_x - 1/c \in \mathbb{Z}$ and $b - x \ge 2$), obeys the unconditional bound
   $$
   b < 10{,}000{,}000.
   $$
   (Extended to coprime $1 \le u \le b^{0.49}$ across all $0 \le x < b$, and up to $u \le \exp(0.020\,b)$ asymptotically / $u \le \exp(0.0058\,b)$ explicitly for $x \le 3\lfloor b/7\rfloor$.)
4. **Theorem 1.4 (Complete Unconditional Classification over all $\mathbb{Z}_{\ge 1}$):** Combining $b < 10{,}000{,}000$ with exact enumeration for $1 \le b \le 500$ and a rigorous 64-bit integer-interval sorting sieve ($S = 2^{58}$) plus exact `Fraction` Euler–Maclaurin + $\operatorname{atanh}$ certification over $490 \le b \le 10{,}000{,}000$ (eliminating all $490$ survivors in 0.33s; closest pair $(85{,}947,\, 4{,}692{,}574)$ near $m=4$ with $\|H_b - H_x\| \ge 2.6456 \times 10^{-14}$):
   - $H_b - H_x + 1/c \in \mathbb{Z}$ has **exactly six solutions**: overlapping $(0,1,1), (0,2,2), (1,2,2)$ and **unique three disjoint ($c>b$) solutions $(0,3,6), (1,3,6), (2,6,20)$**.
   - $H_b - H_x - 1/c \in \mathbb{Z}$ ($b - x \ge 2$, excluding the trivial family $(b-1,b,b)$) has **exactly three solutions**: overlapping $(0,2,2)$ and **unique two disjoint ($c>b$) solutions $(0,4,12), (1,4,12)$**.

**Six key proof simplifications in `v0.5.0`:** (1) exact positive Chu–Vandermonde identity $Q = \sum_{l=0}^a \binom{a}{l}\binom{b}{l}\binom{6a-l}{3a} > 0$ + 1-line binomial theorem bound (eliminating Stirling, integrals, convexity, and 14-pair case checks while lowering $\kappa_*$ below $0.980$); (2) telescoping majorant $\sum_{k=a+1}^\infty \frac{1}{(k+7a-1)(k+7a)} = \frac{1}{8a}$ + concavity of $F$ on $(1,2)$ for $I$ (eliminating the $k=100a$ tail split); (3) direct one-sided Büthe (2018, Thm. 2) bound $0 < x - \vartheta(x) \le 1.95\sqrt{x}$ + Dusart (2018, Thm. 4.2) + Rosser–Schoenfeld (1962, Thm. 9), lowering $b_0$ from $29{,}050{,}000$ to $10{,}000{,}000$; (4) direct application of Erdős–Niven (1946, Thm. 2) for $H_b - H_x \neq 1/c$ ($b-x\ge 2$); (5) analytic Büthe bound ($<10{,}300$) in the $K=80$ monotone-path denominator estimate; (6) direct application of the NIST Handbook (Olver et al., 2010, eq. (5.11.2) and §5.11(ii)) for the alternating Euler–Maclaurin bracket.

---

## Earlier Release `v0.4.0` (25 December 2026, DOI `10.5281/zenodo.25619559`, Archived)

Building directly on our earlier singleton linear-form preprint (`v0.2.0-preprint`) and full Lean 4 formalization of ineffective finiteness (`v0.3.0`/`v0.3.1`), **`v0.4.0`** delivers a complete, journal-submission-ready LaTeX manuscript ([`manuscript/singleton-complete-classification.tex`](manuscript/singleton-complete-classification.tex)) together with a zero-floating-point exact verifier ([`diagnostics/verify_e288_singleton_complete.py`](diagnostics/verify_e288_singleton_complete.py), replay log [`logs/singleton_complete_verification_20261225.log`](logs/singleton_complete_verification_20261225.log), `PASS_TIER_3` in ~2.5s) and detailed Chinese audit report ([`manuscript/receipts/E288_Singleton_Complete_Classification_Audit_20261225_zh.md`](manuscript/receipts/E288_Singleton_Complete_Classification_Audit_20261225_zh.md)).

### Main Theorems in `v0.4.0`

1. **Theorem 1 (Uniform Exponential Separation):** Let $\kappa_* := (\lambda_Q - \lambda_I)/7 = 0.98127253\dots$. Asymptotically, $\|H_b - H_x\| > \exp(-\kappa b)$ for every $\kappa > \kappa_*$ uniformly in $0\le x < b$. **Unconditionally and explicitly**, for every integer $b \ge 29{,}050{,}000$ and every $0 \le x < b$,
   $$
   \|H_b - H_x\| > \exp(-0.982\, b).
   $$
2. **Corollary 1.2 (Exponential Rational-Target Separation):** For $0 \le x \le 3\lfloor b/7\rfloor$, $|H_b - H_x - m/q| > \exp(-\kappa b)$ holds asymptotically up to $1 \le q \le \exp(0.017\,b)$, and explicitly for all $b \ge 29{,}050{,}000$ and $1 \le q \le \exp(10^{-4} b)$ with $\kappa = 0.982$.
3. **Theorem 2 (Effective Finiteness, Both Signs & Bounded Numerators):** Every integer triple $(x,b,c)$ ($0\le x < b$, $c\ge 1$) satisfying $H_b - H_x + 1/c \in \mathbb{Z}$, or ($H_b - H_x - 1/c \in \mathbb{Z}$ and $b - x \ge 2$), obeys the unconditional bound
   $$
   b < 29{,}050{,}000.
   $$
   (Extended to coprime $1 \le u \le b^{0.49}$ across all $0 \le x < b$, and up to $u \le \exp(0.018\,b)$ asymptotically / $u \le \exp(0.0047\,b)$ explicitly for $x \le 3\lfloor b/7\rfloor$.)
4. **Theorem 3 (Complete Unconditional Classification over all $\mathbb{N}$):** Combining $b < 29{,}050{,}000$ with exact enumeration for $1 \le b \le 500$ and a rigorous 64-bit integer-interval sorting sieve ($S = 2^{58}$) plus exact `Fraction` Euler–Maclaurin + $\operatorname{atanh}$ certification over $490 \le b \le 30{,}000{,}000$ (eliminating all $13{,}286$ survivors; closest pair $(1{,}361{,}698, 27{,}350{,}445)$ near $m=3$ with $\|H_b - H_x\| \ge 6.7588 \times 10^{-17}$):
   - $H_b - H_x + 1/c \in \mathbb{Z}$ has **exactly six solutions**: overlapping $(0,1,1), (0,2,2), (1,2,2)$ and **unique three disjoint ($c>b$) solutions $(0,3,6), (1,3,6), (2,6,20)$**.
   - $H_b - H_x - 1/c \in \mathbb{Z}$ ($b - x \ge 2$, excluding the trivial family $(b-1,b,b)$) has **exactly three solutions**: overlapping $(0,2,2)$ and **unique two disjoint ($c>b$) solutions $(0,4,12), (1,4,12)$**.

**Key upgrades enabling $b < 29{,}050{,}000$ and complete classification:** (1) newly identified **sixth prime zone Row $\mathrm{II}_0$** ($t \in (2/7, 1/3)$ for $j \ge 1$, boosting the $I$-contraction margin by $2.7\times$ to $0.1196a$); (2) elementary **real-part $\arctan$ integral** + pure-integer majorant $U(b)$ eliminating complex contour integration and half-integer Gamma asymptotics; (3) **3-line Kürschák $2$-adic bound** ($b-x<2c$) + **6-line self-contained proof** of $H_b - H_x \neq 1/c$ ($b-x\ge 2$); (4) **monotone-path bad-prime bound** ($K=80$, cutting the bottleneck from $10^{89}$ to $<10^6$); (5) two-regime explicit Chebyshev closure using only two-sided Büthe (2018, Thm. 2) and Dusart (2018, Thm. 4.2) with no RH assumption.

> **Originality Audit (as of 25 December 2026):** A targeted check of accessible public sources through 25 December 2026 (arXiv, `erdosproblems.com/288`, GitHub, ResearchGate, `itsdavis.com`, and harmonic-denominator / Padé linear-form literature) found **no prior third-party proof** of uniform exponential separation $\|H_b-H_x\|>\exp(-\kappa b)$ ($\kappa<1$), Row $\mathrm{II}_0$, the explicit threshold $b<29{,}050{,}000$, or the complete unconditional classification over $\mathbb{N}$ of $H_b - H_x \pm 1/c \in \mathbb{Z}$. All `v0.4.0` results build directly on our own `v0.2.0`/`v0.3.0`/`v0.3.1` releases. See [`SOURCES.md`](SOURCES.md) for the complete literature positioning and academic-integrity disclaimer (unrefereed preprint; not an exhaustive priority guarantee). **The general two-interval Erdős–Graham Problem #288 ($h\ge 2$ variable lengths) remains open.**

---

## Full Lean 4 Proof of Ineffective Singleton Finiteness (`v0.3.0` / `v0.3.1`, Retained)

There are only finitely many triples of natural numbers with $0 \le x < b$, $c \ge 1$ and $H_b-H_x+1/c \in \mathbb Z$. This includes $c \le b$. The Lean proof also establishes exponential separation ($\exp(-0.99\,b)$) unconditionally without identifying the last solution. The general two-interval problem remains open.

- [Standalone Lean 4.36.0 project (`erdos288-singleton/`)](erdos288-singleton/README.md) · [Theorem statements](erdos288-singleton/Erdos288/Statement.lean) (`singleton_finite_harmonic`, `separation_harmonic`) · [Axiom audit (159 declarations)](erdos288-singleton/checks/axioms.txt)
- [Closed-interval Formal Conjectures variant (`singleton-interval/`)](singleton-interval/SingletonInterval.lean) (`Erdos288.erdos_288.variants.i2_card_eq_1`) · [Verification and `leanchecker` replay](singleton-interval/README.md)
- Archived in [`v0.3.0` (`10.5281/zenodo.25532621`)](https://doi.org/10.5281/zenodo.25532621) and extended with the closed-interval bijection and kernel replay logs in `v0.3.1`. Note that the `v0.4.0` explicit bound ($b < 29{,}050{,}000$), $-1/c$ sign, and complete classification (Theorem 3) are paper + exact Python `Fraction`/SymPy proofs and have not yet been formalized end-to-end in Lean (see [`AUDIT.md`](AUDIT.md)).

---

> **Joint Research & Attribution Statement (共同研究成果)**  
> This entire repository represents joint research by **Ao Yuan (袁奥, First Author)** and **Qikai Gao (高祺凯, Second Author)** on [Erdős–Graham Problem #288, printed p. 34, item (a)](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=30).  
> - **All statistical, probabilistic, anti-concentration, and denominator-density analyses** across the project are credited to **Qikai Gao (高祺凯, Second Author)**.  
> - **Three key breakthroughs** across `v0.2.0`–`v0.4.0` were directly inspired by **Qikai Gao (高祺凯)**:
>   1. **v11 elementary explicit vanishing-order bound** ($J_0(d)\le B_d=\exp(O(d\log d))$ via exact forward differences of $V(w)$, Casoratian, exponential-polynomial Wronskian, and Cramer's rule) and the $d\le 15$ discovery of $J_0(d)=\lfloor(d^2+2d)/2\rfloor$ / target **E1-J5** $\longrightarrow$ directly inspired [`manuscript/multiplicity-padic.md`](manuscript/multiplicity-padic.md) and its end-to-end Tier 3 Lean 4 proof [`lean/Erdos288/MultiplicityPadic.lean`](lean/Erdos288/MultiplicityPadic.lean);
>   2. **SE line (detached-tail deterministic anti-concentration)** isolating $\|H_b-H_x\|$ independently of the right interval $I_2$ $\longrightarrow$ directly inspired Theorem A ($\|H_b-H_x\|>\exp(-0.99b)$) in [`manuscript/singleton-linear-form.md`](manuscript/singleton-linear-form.md), Theorem 1 & Theorem 3 in [`manuscript/singleton-complete-classification.tex`](manuscript/singleton-complete-classification.tex), and the detached separation framing in [`manuscript/multiendpoint.md`](manuscript/multiendpoint.md);
>   3. **EX-A1 / EX-A2 denominator profile density integral** $\log\operatorname{den}(S_N)=N\int_0^1 \mathbf{1}_{F_N(t)\ne 0}\,dt + o(N)$ $\longrightarrow$ directly inspired the prime-interval fractional-part density gain integral in [`manuscript/singleton-linear-form.md`](manuscript/singleton-linear-form.md) §3 and its six-zone upgrade in [`manuscript/singleton-complete-classification.tex`](manuscript/singleton-complete-classification.tex) §5.  
> See [`SOURCES.md`](SOURCES.md) for the complete contribution matrix, 2025–2026 literature originality audit, and academic integrity statement.

For integers $0\le x<b<c\le d$, let $H_0=0$, $H_n=\sum_{i=1}^n 1/i$, $L_{\mathrm{left}}=b-x$, $h=d-c+1$ (denoted $L$ in `preprint.md`), and $\delta=H_d-H_{c-1}$. Erdős–Graham Problem #288 asks whether there are only finitely many integer solutions to
$$
(H_b - H_x) + (H_d - H_{c-1}) = m \in \mathbb{Z}_{\ge 1},
$$
including the special case of a single extra reciprocal ($h=1$: $H_b - H_x + 1/c \in \mathbb{Z}$). **The general two-interval finiteness problem ($h\ge 2$ arbitrary variable lengths) remains open.**

---

## Earlier Results Retained (`v0.2.0-preprint` & `v0.1.0-preprint`)

We strictly distinguish **Tier 3** (Lean 4.36.0 kernel-checked theorems, zero `sorry`, standard axioms only), **Tier 2** (exact arbitrary-precision Python / `Fraction` / SymPy finite verifications), and **Tier 1** (asymptotic/explicit paper proofs, red-teamed internally, awaiting independent human peer review).

### `v0.2.0-preprint` (19 December 2026, DOI [`10.5281/zenodo.25405572`](https://doi.org/10.5281/zenodo.25405572))

| Result | Main Statement | Manuscript & Receipt | Evidence Tier |
|---|---|---|---|
| **Uniform exponential separation & unconditional $h=1$ singleton finiteness** | **Theorem A:** $\|H_b-H_x\|>\exp(-0.99b)$ uniformly for $0\le x<b$ and large $b$. **Corollary B:** Only finitely many integer triples $(x,b,c)$ satisfy $0\le x<b$, $c\ge 1$, $H_b-H_x+1/c\in\mathbb Z$ (unrestricted $c$, including $x=0$). *(Upgraded in `v0.3.0`/`v0.3.1` to full Lean 4 proof and in `v0.4.0` to complete classification.)* | [`singleton-linear-form.md`](manuscript/singleton-linear-form.md)<br>[Audit receipt](manuscript/receipts/E288_Singleton_Linear_Form_Audit_Receipt_20261219.md) | **Tier 3** full Lean (`erdos288-singleton/`, `v0.3.0`/`v0.3.1`) + `SingletonLinearFormCore.lean` (**28 theorems**) + [exact script](diagnostics/verify_e288_singleton_form.py) |
| **Multi-endpoint separation & $(\log X)^{o(1)}$ counts for large totals** | For fixed $0<\tau<1$, $N_\tau(X)\ll_\tau \exp(C_\tau(\log\log X)^{9/10})=(\log X)^{o(1)}$ for $x\ge b^\tau$ (covering $\alpha\log b\le m\le (1-\alpha)\log b$); §9 extends to $x\ge \exp(\tau B/L(S_b))$ including $m\le B(1-\alpha\log S_b/S_b^{1/4})$. *(Inspired by Qikai Gao's v11 multiplicity program & SE line.)* | [`multiendpoint.md`](manuscript/multiendpoint.md)<br>[Audit receipt](manuscript/receipts/E288_MultiEndpoint_Audit_Receipt_20261219.md) | **Tier 1** manuscript (5 audit gaps repaired) + **Tier 3** core (`MultiEndpointCore.lean`, **26 theorems**) + [finite script](diagnostics/verify_e288_multiendpoint.py) |
| **Quadratic formal vanishing order (E1-J5)** | For every $d\ge 1$, prime $p>d+1$, and nonzero $P(w,Y)$ of degree $\le d$ over any characteristic-0 field (incl. $\mathbb C$), $J_0(d)\le d(p-2)<2d^2$, removing the external Gabrielov (1995) Pfaffian black box. *(Directly inspired by Qikai Gao's v11 method & $d\le 15$ discovery $J_0(d)=\lfloor(d^2+2d)/2\rfloor$.)* | [`multiplicity-padic.md`](manuscript/multiplicity-padic.md)<br>[Lean receipt](manuscript/receipts/E288_Lean_Supplement_Receipt_20261219.md) | **Full End-to-End Tier 3** (`MultiplicityPadic.lean`, **16 theorems**, zero `sorry`, standard axioms) + [exact script](diagnostics/verify_e288_multiplicity.py) |
| **Proportional-length classification `1/16 → 1/44`** | For disjoint intervals, if $b<65{,}536$ or $16h\ge b-x$ (upgraded to $44h\ge b-x$ via Stage 0/1/2 exact `Fraction` prime-cluster chains), the only solutions are the 3 known triples $([1,3],[6,6])$, $([2,3],[6,6])$, $([3,6],[20,20])$. | [`sixteenth-to-44.md`](manuscript/sixteenth-to-44.md)<br>[Lean receipt](manuscript/receipts/E288_Lean_Supplement_Receipt_20261219.md) | **Tier 1 + Tier 2** ([verify_e288_sixteenth.py](diagnostics/verify_e288_sixteenth.py), [verify_1_44.py](diagnostics/verify_1_44.py), [replay log](diagnostics/verify_1_44_local_replay.log)) + **Tier 3** engine (`DividedDiffCert.lean`, **17 theorems**) |
| **Growing-total finiteness ($S^{2/3}$)** | Unconditional finiteness for both lengths variable when $1\le m\le (\log b)\exp(-C(\log\log b)^{2/3})$ (sharpening $\theta>6/7$ to $2/3$). | [`interpolation-separation.md`](manuscript/interpolation-separation.md) | **Tier 1** manuscript + [finite script](diagnostics/verify_e288_interpolation.py) |
| **v8.4 algebraic & $p^2$-CRT shift-collision core** | Exact $h=2$ parabola, $h=3$ cubic, $b=2^k$ nesting, AP $p^2$-CRT shift collision, and corrected Cauchy–Schwarz shift-collision cardinality bounds. | [Lean receipt](manuscript/receipts/E288_Lean_Supplement_Receipt_20261219.md) | **Tier 3** (`V84Core.lean`, **15 theorems**, zero `sorry`, standard axioms) |

### Baseline from `v0.1.0-preprint` (18 December 2026, DOI [`10.5281/zenodo.25368936`](https://doi.org/10.5281/zenodo.25368936))

For sufficiently large $X$, uniformly in $U \ge 1$ (see [`manuscript/preprint.md`](manuscript/preprint.md) and [`manuscript/effective-constants.md`](manuscript/effective-constants.md)):

$$
N(X) \ll \frac{(\log X)^2}{\log\log X}, \qquad
\sum_I \binom{m_I}{2} \ll \log X, \qquad
N(X, U) \ll U \log(2U) \log X,
$$
together with $O(\log X)$ under the cutoff $d \le X$, two-signed scale separation $\log c \gg (\log b)^2/\log\log b$, effective constants via a $1001$-step graded-lexicographic induction, and **32** zero-`sorry` Lean 4 core theorems (`R1Core.lean` + `R1AnalyticCore.lean`).

---

## Repository Structure

| Path | Description |
|---|---|
| [`manuscript/singleton-complete-classification.tex`](manuscript/singleton-complete-classification.tex) | **`v0.4.0` journal-submission LaTeX manuscript (`amsart`)**: 6-zone uniform exponential separation ($\kappa_*=0.98127\dots$, explicit $b\ge 29{,}050{,}000$), rational-target separation, effective bound $b<29{,}050{,}000$, and complete classification over $\mathbb{N}$ of $H_b-H_x\pm 1/c\in\mathbb{Z}$. |
| [`diagnostics/verify_e288_singleton_complete.py`](diagnostics/verify_e288_singleton_complete.py) | **`v0.4.0` zero-floating-point exact verifier** (`PASS_TIER_3` in ~2.5s): 168 6-zone vertices, exact `Fraction` two-regime closure, $1\le b\le 500$ exact enumeration, 64-bit integer sorting sieve + exact rational Euler–Maclaurin elimination up to $b=30{,}000{,}000$, and SymPy checks. |
| [`logs/singleton_complete_verification_20261225.log`](logs/singleton_complete_verification_20261225.log) | Verbatim `v0.4.0` verification log (`PASS_TIER_3`, exit code 0) and [`logs/v0.4.0_SHA256SUMS.txt`](logs/v0.4.0_SHA256SUMS.txt) checksum manifest. |
| [`manuscript/receipts/E288_Singleton_Complete_Classification_Audit_20261225_zh.md`](manuscript/receipts/E288_Singleton_Complete_Classification_Audit_20261225_zh.md) | Chinese literature survey, 8-point red-team repair/upgrade audit, and submission guide for `v0.4.0`. |
| [`erdos288-singleton/`](erdos288-singleton/README.md) & [`singleton-interval/`](singleton-interval/README.md) | **`v0.3.0` / `v0.3.1` full Lean 4.36.0 proof** of unconditional ineffective $+1/c$ singleton finiteness (`159` audited declarations + Formal Conjectures closed-interval variant `erdos_288.variants.i2_card_eq_1` + `leanchecker` replay). |
| [`SOURCES.md`](SOURCES.md) | Joint authorship matrix, dedicated attribution to Qikai Gao, updated 25 December 2026 literature originality audit, and academic integrity statement. |
| [`AUDIT.md`](AUDIT.md) | Unified verification inventory across `lean/` (134 theorems), `erdos288-singleton/` + `singleton-interval/` (159+3 theorems), `v0.4.0` exact arithmetic (`PASS_TIER_3`), and explicit formalization boundaries. |
| [`manuscript/`](manuscript/singleton-linear-form.md) | Earlier `v0.1.0`–`v0.2.0` preprints (`singleton-linear-form.md`, `multiendpoint.md`, `multiplicity-padic.md`, `sixteenth-to-44.md`, `interpolation-separation.md`, `preprint.md`, `effective-constants.md`) and `receipts/`. |
| [`lean/`](lean/Erdos288.lean) | `v0.1.0`–`v0.2.0` Lean 4.36.0 / Mathlib package (**134** zero-`sorry` public theorems across 7 modules and 6 `*AxiomCheck.lean` scripts). |
| [`diagnostics/`](diagnostics/verify_e288_singleton_form.py) | Earlier `v0.1.0`–`v0.2.0` exact Python verification scripts and replay logs. |
| [`logs/`](logs/v0.2.0_axioms.txt) | Verbatim Lean 4 build, `#print axioms`, and Python exact-verification logs. |
| [`CITATION.cff`](CITATION.cff) | Machine-readable citation metadata (GitHub & Zenodo compatible, updated to `v0.4.0`). |

---

## Verification & Reproducibility

### 1. `v0.4.0` Complete Classification Exact Verification (~2.5 seconds, Zero Floating-Point Trust)

Requires Python 3.10+ with `numpy` (and `sympy` when passing `--symbolic`):

```bash
python -I -B diagnostics/verify_e288_singleton_complete.py --symbolic
```

Reproduces all 9 verification stages (unit/adversarial fixtures, 3,204 mod-$p^2$ lifts, 168 six-zone vertices, $b\le 364$ block divisibility, pure-`Fraction` two-regime closure at $b_0=29{,}050{,}000$, exact $b\le 500$ enumeration, prime-product check, 64-bit integer sorting sieve + exact rational elimination up to $b=30{,}000{,}000$, and SymPy symbolic checks).

### 2. `v0.3.0` / `v0.3.1` Full Lean 4.36.0 Proof of Ineffective Singleton Finiteness

See [`erdos288-singleton/README.md`](erdos288-singleton/README.md) and [`singleton-interval/README.md`](singleton-interval/README.md):

```bash
cd erdos288-singleton
lake exe cache get
lake build Erdos288
lake env lean -E warning checks/StatementCheck.lean
lake env lean -E warning Audit.lean
python -B checks/check_audit.py
lake env lean -E warning ../singleton-interval/SingletonInterval.lean
```

### 3. `v0.1.0`–`v0.2.0` Lean 4.36.0 Core Package (134 Theorems) & Diagnostics

```bash
cd lean
lake exe cache get
lake build
lake env lean R1CoreAxiomCheck.lean
lake env lean V84CoreAxiomCheck.lean
lake env lean DividedDiffCertAxiomCheck.lean
lake env lean MultiplicityPadicAxiomCheck.lean
lake env lean MultiEndpointCoreAxiomCheck.lean
lake env lean SingletonLinearFormCoreAxiomCheck.lean
```

```bash
# Earlier exact Python scripts
python -I -B diagnostics/independent_checks.py
python -I -B diagnostics/verify_e288_singleton_form.py
python -I -B diagnostics/verify_1_44.py
python -I -B diagnostics/verify_e288_sixteenth.py
python -I -B diagnostics/verify_e288_multiendpoint.py
python -I -B diagnostics/verify_e288_multiplicity.py
python -I -B diagnostics/verify_e288_interpolation.py
```

---

## Citation

Use the `v0.5.0` version DOI [`10.5281/zenodo.25630013`](https://doi.org/10.5281/zenodo.25630013) (or the permanent Zenodo Concept DOI [`10.5281/zenodo.25368935`](https://doi.org/10.5281/zenodo.25368935) for all versions), or see [`CITATION.cff`](CITATION.cff) and [all versions on Zenodo](https://doi.org/10.5281/zenodo.25368935).

```bibtex
@misc{gao_yuan_2026_erdos288_v050,
  author       = {Gao, Qikai and Yuan, Ao},
  title        = {Uniform Exponential Separation of Interval Harmonic Sums and Complete Classification of the Singleton-Tail Case of {Erd\H{o}s}--{Graham} Problem \#288},
  year         = {2026},
  month        = dec,
  doi          = {10.5281/zenodo.25630013},
  url          = {https://doi.org/10.5281/zenodo.25630013},
  howpublished = {Preprint, exact verification suite, and Lean 4 formalization, Zenodo / GitHub repository \texttt{erdos-288-log-bounds}},
  version      = {0.5.0}
}
```

## Notes, Acknowledgements, and License

- This repository presents independent unrefereed joint research and verification artifacts by **Qikai Gao** and **Ao Yuan** (China University of Mining and Technology, listed alphabetically by surname according to mathematical convention). This work received no external funding.
- We thank our mathematics instructor **Jun Liu** (刘军, China University of Mining and Technology) for guidance and support, and our class assistant **Fenghe Dong** (董丰赫, China University of Mining and Technology) for helpful suggestions on manuscript writing and exposition.
- AI systems—specifically **GPT 6.3 Astra** and **Gemini Neon** (as well as earlier exploratory assistance noted in `v0.1.0`–`v0.4.0`)—assisted with mathematical exploration, independent proof checking, exact verification scripting, Lean 4 formalization, and manuscript editing. The authors independently verified all mathematical arguments, citations, and computational outputs and retain full responsibility for the work.
- **License:** Code in `lean/`, `erdos288-singleton/`, `singleton-interval/`, and `diagnostics/` is released under the [MIT License](LICENSE); manuscript text in `manuscript/`, `README.md`, `SOURCES.md`, and `AUDIT.md` is released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
