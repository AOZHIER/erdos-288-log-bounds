# Harmonic Intervals, Singleton Finiteness, and Multi-Endpoint Counts (Erdős Problem #288)

## Full Lean proof of singleton finiteness (P1 v3)

There are only finitely many triples of natural numbers with $0 \le x < b$, $c \ge 1$ and $H_b-H_x+1/c \in \mathbb Z$. This includes $c \le b$. The proof also establishes exponential separation. The general two-interval problem remains open.

[Closed-interval theorem in Lean](singleton-interval/SingletonInterval.lean) · [Verification and replay](singleton-interval/README.md)

The [v0.3.0 Zenodo archive](https://doi.org/10.5281/zenodo.25532621) contains the original singleton proof. Version v0.3.1 adds the closed-interval statement, the solution-set bijection and the verification logs.

See the [standalone Lean project](erdos288-singleton/README.md), [theorem statements](erdos288-singleton/Erdos288/Statement.lean) and [axiom audit](erdos288-singleton/checks/axioms.txt). Run the replay commands from `erdos288-singleton/`. The release details, DOI and verification levels below describe the earlier preprint.


**Authors:** **Ao Yuan (袁奥, First Author)** and **Qikai Gao (高祺凯, Second Author)** · **Release:** `v0.2.0-preprint` (19 December 2026; supersedes `v0.1.0-preprint`) · **DOI:** [`10.5281/zenodo.25405572`](https://doi.org/10.5281/zenodo.25405572)

> **Joint Research & Attribution Statement (共同研究成果)**  
> This entire repository represents joint research by **Ao Yuan (袁奥, First Author)** and **Qikai Gao (高祺凯, Second Author)** on [Erdős–Graham Problem #288, printed p. 34, item (a)](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=30).  
> - **All statistical, probabilistic, anti-concentration, and denominator-density analyses** across the project are credited to **Qikai Gao (高祺凯, Second Author)**.  
> - **Three key breakthroughs in `v0.2.0-preprint`** were directly inspired by **Qikai Gao (高祺凯)**:
>   1. **v11 elementary explicit vanishing-order bound** ($J_0(d)\le B_d=\exp(O(d\log d))$ via exact forward differences of $V(w)$, Casoratian, exponential-polynomial Wronskian, and Cramer's rule) and the $d\le 15$ discovery of $J_0(d)=\lfloor(d^2+2d)/2\rfloor$ / target **E1-J5** $\longrightarrow$ directly inspired [`manuscript/multiplicity-padic.md`](manuscript/multiplicity-padic.md) and its end-to-end Tier 3 Lean 4 proof [`lean/Erdos288/MultiplicityPadic.lean`](lean/Erdos288/MultiplicityPadic.lean);
>   2. **SE line (detached-tail deterministic anti-concentration)** isolating $\|H_b-H_x\|$ independently of the right interval $I_2$ $\longrightarrow$ directly inspired Theorem A ($\|H_b-H_x\|>\exp(-0.99b)$) in [`manuscript/singleton-linear-form.md`](manuscript/singleton-linear-form.md) and the detached separation framing in [`manuscript/multiendpoint.md`](manuscript/multiendpoint.md);
>   3. **EX-A1 / EX-A2 denominator profile density integral** $\log\operatorname{den}(S_N)=N\int_0^1 \mathbf{1}_{F_N(t)\ne 0}\,dt + o(N)$ $\longrightarrow$ directly inspired the prime-interval fractional-part density gain integral in [`manuscript/singleton-linear-form.md`](manuscript/singleton-linear-form.md) §3.  
> See [`SOURCES.md`](SOURCES.md) for the complete contribution matrix, 2025–2026 literature originality audit, and academic integrity statement.

For integers $0\le x<b<c\le d$, let $H_0=0$, $H_n=\sum_{i=1}^n 1/i$, $L_{\mathrm{left}}=b-x$, $h=d-c+1$ (denoted $L$ in `preprint.md`), and $\delta=H_d-H_{c-1}$. Erdős–Graham Problem #288 asks whether there are only finitely many integer solutions to
$$
(H_b - H_x) + (H_d - H_{c-1}) = m \in \mathbb{Z}_{\ge 1},
$$
including the special case of a single extra reciprocal ($h=1$: $H_b - H_x + 1/c \in \mathbb{Z}$). **The general two-interval finiteness problem ($h\ge 2$ arbitrary variable lengths) remains open.**

---

## Main Results (`v0.2.0-preprint`)

We strictly distinguish **Tier 3** (Lean 4.36.0 kernel-checked theorems, zero `sorry`, standard axioms only), **Tier 2** (exact arbitrary-precision Python / `Fraction` finite verifications), and **Tier 1** (asymptotic paper proofs, red-teamed internally, awaiting independent human peer review).

### New in `v0.2.0-preprint` (19 December 2026)

| Result | Main Statement | Manuscript & Receipt | Evidence Tier |
|---|---|---|---|
| **Uniform exponential separation & unconditional $h=1$ singleton finiteness** | **Theorem A:** $\|H_b-H_x\|>\exp(-0.99b)$ uniformly for $0\le x<b$ and large $b$. **Corollary B:** Only finitely many integer triples $(x,b,c)$ satisfy $0\le x<b$, $c\ge 1$, $H_b-H_x+1/c\in\mathbb Z$ (unrestricted $c$, including $x=0$). *(Inspired by Qikai Gao's SE line & EX-A1/EX-A2 density integral.)* | [`singleton-linear-form.md`](manuscript/singleton-linear-form.md)<br>[Audit receipt](manuscript/receipts/E288_Singleton_Linear_Form_Audit_Receipt_20261219.md) | **Tier 1** manuscript + **Tier 3** core (`SingletonLinearFormCore.lean`, **28 theorems**, incl. full $\mathbb Z$ Lucas (7) & mod-$p^2$ lift (9)) + [exact script](diagnostics/verify_e288_singleton_form.py) |
| **Multi-endpoint separation & $(\log X)^{o(1)}$ counts for large totals** | For fixed $0<\tau<1$, $N_\tau(X)\ll_\tau \exp(C_\tau(\log\log X)^{9/10})=(\log X)^{o(1)}$ for $x\ge b^\tau$ (covering $\alpha\log b\le m\le (1-\alpha)\log b$); §9 extends to $x\ge \exp(\tau B/L(S_b))$ including $m\le B(1-\alpha\log S_b/S_b^{1/4})$. *(Inspired by Qikai Gao's v11 multiplicity program & SE line.)* | [`multiendpoint.md`](manuscript/multiendpoint.md)<br>[Audit receipt](manuscript/receipts/E288_MultiEndpoint_Audit_Receipt_20261219.md) | **Tier 1** manuscript (5 audit gaps repaired) + **Tier 3** core (`MultiEndpointCore.lean`, **26 theorems**) + [finite script](diagnostics/verify_e288_multiendpoint.py) |
| **Quadratic formal vanishing order (E1-J5)** | For every $d\ge 1$, prime $p>d+1$, and nonzero $P(w,Y)$ of degree $\le d$ over any characteristic-0 field (incl. $\mathbb C$), $J_0(d)\le d(p-2)<2d^2$, removing the external Gabrielov (1995) Pfaffian black box. *(Directly inspired by Qikai Gao's v11 method & $d\le 15$ discovery $J_0(d)=\lfloor(d^2+2d)/2\rfloor$.)* | [`multiplicity-padic.md`](manuscript/multiplicity-padic.md)<br>[Lean receipt](manuscript/receipts/E288_Lean_Supplement_Receipt_20261219.md) | **Full End-to-End Tier 3** (`MultiplicityPadic.lean`, **16 theorems**, zero `sorry`, standard axioms) + [exact script](diagnostics/verify_e288_multiplicity.py) |
| **Proportional-length classification `1/16 → 1/44`** | For disjoint intervals, if $b<65{,}536$ or $16h\ge b-x$ (upgraded to $44h\ge b-x$ via Stage 0/1/2 exact `Fraction` prime-cluster chains), the only solutions are the 3 known triples $([1,3],[6,6])$, $([2,3],[6,6])$, $([3,6],[20,20])$. | [`sixteenth-to-44.md`](manuscript/sixteenth-to-44.md)<br>[Lean receipt](manuscript/receipts/E288_Lean_Supplement_Receipt_20261219.md) | **Tier 1 + Tier 2** ([verify_e288_sixteenth.py](diagnostics/verify_e288_sixteenth.py), [verify_1_44.py](diagnostics/verify_1_44.py), [replay log](diagnostics/verify_1_44_local_replay.log)) + **Tier 3** engine (`DividedDiffCert.lean`, **17 theorems**) |
| **Growing-total finiteness ($S^{2/3}$)** | Unconditional finiteness for both lengths variable when $1\le m\le (\log b)\exp(-C(\log\log b)^{2/3})$ (sharpening $\theta>6/7$ to $2/3$). | [`interpolation-separation.md`](manuscript/interpolation-separation.md) | **Tier 1** manuscript + [finite script](diagnostics/verify_e288_interpolation.py) |
| **v8.4 algebraic & $p^2$-CRT shift-collision core** | Exact $h=2$ parabola, $h=3$ cubic, $b=2^k$ nesting, AP $p^2$-CRT shift collision, and corrected Cauchy–Schwarz shift-collision cardinality bounds. | [Lean receipt](manuscript/receipts/E288_Lean_Supplement_Receipt_20261219.md) | **Tier 3** (`V84Core.lean`, **15 theorems**, zero `sorry`, standard axioms) |

### Baseline from `v0.1.0-preprint` (18 December 2026, Retained)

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
| [`SOURCES.md`](SOURCES.md) | Joint authorship matrix, dedicated attribution to Qikai Gao, 2025–2026 literature originality audit, and academic integrity statement. |
| [`AUDIT.md`](AUDIT.md) | Complete Lean 4.36.0 kernel verification inventory (**134 zero-`sorry` theorems** across 6 audit scripts) and explicit unformalized boundary. |
| [`manuscript/singleton-linear-form.md`](manuscript/singleton-linear-form.md) | Theorem A ($\|H_b-H_x\|>e^{-0.99b}$) & Corollary B (unconditional $h=1$ singleton finiteness). |
| [`manuscript/multiendpoint.md`](manuscript/multiendpoint.md) | Multi-endpoint separation & $(\log X)^{o(1)}$ counting for $x\ge b^\tau$ and variable-$\tau$ §9. |
| [`manuscript/multiplicity-padic.md`](manuscript/multiplicity-padic.md) | Elementary $p$-adic proof of quadratic vanishing order $J_0(d)<2d^2$ (end-to-end Tier 3 Lean certified). |
| [`manuscript/sixteenth-to-44.md`](manuscript/sixteenth-to-44.md) | Complete classification for $b<65{,}536$ or $16h\ge b-x$ plus `1/16 → 1/44` exact upgrade. |
| [`manuscript/interpolation-separation.md`](manuscript/interpolation-separation.md) | Growing-total finiteness $1\le m\le B\exp(-C S^{2/3})$. |
| [`manuscript/preprint.md`](manuscript/preprint.md) & [`manuscript/effective-constants.md`](manuscript/effective-constants.md) | `v0.1.0-preprint` main logarithmic-count preprint and effective-constants companion note. |
| [`manuscript/receipts/`](manuscript/receipts/E288_Singleton_Linear_Form_Audit_Receipt_20261219.md) | Line-by-line independent red-team audit receipts and Lean supplement receipts. |
| [`lean/`](lean/Erdos288.lean) | Self-contained Lean 4.36.0 / Mathlib package (**134** zero-`sorry` public theorems: `R1Core`, `R1AnalyticCore`, `V84Core`, `DividedDiffCert`, `MultiplicityPadic`, `MultiEndpointCore`, `SingletonLinearFormCore`) and 6 `*AxiomCheck.lean` scripts. |
| [`diagnostics/`](diagnostics/verify_e288_singleton_form.py) | Exact Python verification scripts (`independent_checks.py`, `verify_e288_singleton_form.py`, `verify_1_44.py`, `verify_e288_sixteenth.py`, `verify_e288_multiendpoint.py`, `verify_e288_multiplicity.py`, `verify_e288_interpolation.py`) and replay logs. |
| [`logs/`](logs/v0.2.0_axioms.txt) | Verbatim Lean 4 build and `#print axioms` logs (including combined [`v0.2.0_axioms.txt`](logs/v0.2.0_axioms.txt) covering all 134 theorems). |
| [`CITATION.cff`](CITATION.cff) | Machine-readable citation metadata (GitHub & Zenodo compatible, updated to `v0.2.0-preprint`). |

---

## Verification & Reproducibility

### 1. Lean 4.36.0 Formalization (134 Core Theorems, Zero `sorry`)

All 134 public theorems in `lean/` compile with zero `sorry`, zero custom axioms, and zero `native_decide`, depending solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` or subsets). See [`AUDIT.md`](AUDIT.md) and [`logs/v0.2.0_axioms.txt`](logs/v0.2.0_axioms.txt).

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

### 2. Python Exact-Arithmetic Diagnostics

Requires Python 3.10+ (stdlib-only scripts run with zero external dependencies; symbolic scripts optionally or directly use SymPy):

```bash
# Standard-library only (no third-party packages required)
python -I -B diagnostics/independent_checks.py
python -I -B diagnostics/verify_e288_singleton_form.py
python -I -B diagnostics/verify_1_44.py
python -I -B diagnostics/verify_e288_sixteenth.py

# Symbolic checks (requires sympy)
python -I -B diagnostics/verify_e288_multiendpoint.py
python -I -B diagnostics/verify_e288_multiplicity.py
python -I -B diagnostics/verify_e288_interpolation.py
```

---

## Citation

The citation below is for the v0.2.0 preprint. For the Lean supplement, see [all versions on Zenodo](https://doi.org/10.5281/zenodo.25368935).

```bibtex
@misc{yuan_gao_2026_erdos288,
  author       = {Yuan, Ao and Gao, Qikai},
  title        = {Harmonic Intervals, Singleton Finiteness, and Multi-Endpoint Counts ({Erd\H{o}s} Problem \#288)},
  year         = {2026},
  month        = dec,
  doi          = {10.5281/zenodo.25405572},
  url          = {https://doi.org/10.5281/zenodo.25405572},
  howpublished = {Preprints and Lean 4 formalization, Zenodo / GitHub repository \texttt{erdos-288-log-bounds}},
  version      = {0.2.0-preprint}
}
```

## Notes and License

- This repository presents unrefereed joint preprints by **Ao Yuan (First Author)** and **Qikai Gao (Second Author)**. AI systems—specifically **Gemini 4 Neon** (Antigravity), **GPT-6.3 Astra** (Codex), and **DeepSeek V4.1 Flash (1214)** (`dsh`)—assisted with proof drafting, independent red-team verification passes, exact verification scripting, and Lean 4 formalization.
- **License:** Code in `lean/` and `diagnostics/` is released under the [MIT License](LICENSE); manuscript text in `manuscript/`, `README.md`, `SOURCES.md`, and `AUDIT.md` is released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
