# Logarithmic Counts and Scale Separation for Harmonic Intervals (Erdős Problem #288)

**Author:** Yuan Ao · **Release:** `v0.1.0-preprint` (18 December 2026) · **DOI:** [`10.5281/zenodo.25368936`](https://doi.org/10.5281/zenodo.25368936)

This repository contains the research preprint, companion effective-constants note, Lean 4 formalization of core lemmas, and exact-arithmetic diagnostics for new counting and scale-separation bounds on [Erdős–Graham Problem #288](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=30):

> Are there only finitely many pairs of disjoint intervals $(x,b]$ and $[c,d]$ ($0\le x<b<c\le d$) such that $(H_b - H_x) + (H_d - H_{c-1}) \in \mathbb{Z}$, where $H_n = \sum_{i=1}^n 1/i$?

While the finiteness conjecture remains open, we establish logarithmic counting bounds for every fixed or bounded right-interval length (and for the unrestricted-position singleton variant), an aggregate pair-charging bound for repeated right intervals, an $O(\log X)$ count under the cutoff $d \le X$, and an improved two-signed scale separation.

---

## Main Results

Let $N(X)$ count full tuples $(x,b,c,d)$ with $0 \le x < b < c \le d$, $b \le X$, and $(H_b-H_x)+(H_d-H_{c-1})\in\mathbb{Z}$. Write $L = d - c + 1$, $N(X,U)$ for the count with $L \le U$, $N_L(X)$ for exact length $L$, and $m_I$ for the multiplicity of each right interval $I = [c,d]$ in $N(X)$.

For sufficiently large $X$, uniformly in $U \ge 1$:

$$
\begin{aligned}
N(X) &\ll \frac{(\log X)^2}{\log\log X}, \\
\sum_I \binom{m_I}{2} &\ll \log X, \\
N(X, U) &\ll U \log(2U) \log X.
\end{aligned}
$$

Immediate consequences include:

- **Fixed right-interval length:** $N_L(X) \ll_L \log X$ for every fixed $L \ge 1$, with no restriction on the right endpoint $d$, the integer total, or the left start $x$.
- **Unrestricted-position singleton variant:** $A(X) = \#\{(a,b,m) : 1 \le a \le b \le X,\ m \ge 1,\ H_b - H_{a-1} + 1/m \in \mathbb{Z}\} \ll \log X$, implying that admissible $b$ have natural density $O(\log X / X) = o(1)$.
- **Cutoff on the right endpoint ($d \le X$):** All lengths together (including overlapping intervals and both signs $\pm$) contribute $O(\log X)$.
- **Two-signed scale separation:** For both signs $H_b - H_x \pm (H_d - H_{c-1}) \in \mathbb{Z}$, we have $\log c \gg (\log b)^2 / \log\log b$ and $L \ll b \log\log b / (\log b)^2$.
- **Effective constants (companion note):** Removing contradiction and compactness via a $1001$-step graded-lexicographic induction, a $5$-step gap ladder, Rosser–Schoenfeld prime bounds, and Mahler's transcendence measure for $e$ makes all implied counting constants effectively computable.

---

## Key Proof Ingredients

1. **Two-signed scale separation (§S):** Combines the valuation divisibility chain $\binom{d}{L} \mid \operatorname{lcm}(c,\ldots,d) \mid \operatorname{lcm}(D_{L-1},Q)$ with a Vandermonde/pigeonhole moment construction on primes in $(b/2,b]$ to force $\log c \gg (\log b)^2/\log\log b$ for both signs.
2. **Quantitative formal-series nonvanishing + perturbed Bombieri–Pila (§1–§2):** Establishes a uniform lower bound $[P(w, G(w/D))]_{AD} \ge e^{-CD}\|P\|$ for polynomials of bidegree at most $(D,4)$ and feeds it into a five-group integer determinant argument to count near-integer harmonic differences in dyadic blocks.
3. **Aggregate pair-charging and half-band spacing (§4–§5):** Cancelling intersections of two left intervals sharing a right interval reduces repeated-interval pairs to signed solutions with right endpoint at most $X$, yielding $\sum_I \binom{m_I}{2} \ll \log X$ without losing a $\log\log X$ factor; distinct representatives for $L \le U$ are then separated multiplicatively via half-band primes.

---

## Repository Structure

| Path | Description |
|---|---|
| [`manuscript/preprint.md`](manuscript/preprint.md) | Full research preprint (§S and §1–§6). |
| [`manuscript/effective-constants.md`](manuscript/effective-constants.md) | Companion note making Lemma 1 and all counting constants effective for all $D \ge 1$. |
| [`lean/Erdos288/R1Core.lean`](lean/Erdos288/R1Core.lean) | 22 zero-`sorry` Lean 4 theorems covering core arithmetic, divisibility, moment, and combinatorial steps in §S and §4–§6. |
| [`lean/Erdos288/R1AnalyticCore.lean`](lean/Erdos288/R1AnalyticCore.lean) | 10 zero-`sorry` Lean 4 theorems covering core grid-interpolation, Wronskian, gap-ladder, and determinant-margin lemmas in §1–§2. |
| [`lean/R1CoreAxiomCheck.lean`](lean/R1CoreAxiomCheck.lean) | Axiom audit checking all 32 public theorems via `#print axioms`. |
| [`diagnostics/independent_checks.py`](diagnostics/independent_checks.py) | Standalone Python 3.11+ (stdlib-only) exact-arithmetic checks for shift identities, Taylor pole coefficients, small-$D$ rank, divisibility grids, and 110-digit digamma remainder spot checks. |
| [`diagnostics/checks.txt`](diagnostics/checks.txt) | Reference output of `diagnostics/independent_checks.py`. |
| [`logs/`](logs/) | Lean 4 build log (`r1_lean_build.log`) and axiom audit log (`r1_lean_axioms.log`). |
| [`CITATION.cff`](CITATION.cff) | Machine-readable citation metadata (GitHub & Zenodo compatible). |

---

## Verification & Reproducibility

### 1. Lean 4 Formalization (32 Core Theorems, Zero `sorry`)

The `lean/` directory is a self-contained Lean 4 / Mathlib (`v4.36.0`) package containing the exact 22-module dependency closure of `Erdos288.R1Core` and `Erdos288.R1AnalyticCore`. All 32 public theorems compile with zero `sorry` and depend solely on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The full asymptotic theorems in the manuscript—which rely on the prime number theorem, Erdős–Niven (1946) Theorem 2, digamma asymptotic remainders, and Hermite/Mahler transcendence of $e$—remain manuscript proofs.

To rebuild and audit locally (fetching precompiled Mathlib oleans first):

```bash
cd lean
lake exe cache get
lake build Erdos288.R1Core Erdos288.R1AnalyticCore
lake env lean R1CoreAxiomCheck.lean
```

### 2. Python Exact-Arithmetic Diagnostics

Requires Python 3.11+ (standard library only, no external dependencies):

```bash
python diagnostics/independent_checks.py
```

---

## Citation

If you reference this preprint or Lean 4 formalization, please cite:

```bibtex
@misc{ao2026erdos288,
  author       = {Yuan Ao},
  title        = {Logarithmic Counts and Scale Separation for Harmonic Intervals ({Erd\H{o}s} Problem \#288)},
  year         = {2026},
  month        = dec,
  doi          = {10.5281/zenodo.25368936},
  url          = {https://doi.org/10.5281/zenodo.25368936},
  howpublished = {Preprint and Lean 4 formalization, Zenodo / GitHub repository \texttt{erdos-288-log-bounds}},
  version      = {0.1.0-preprint}
}
```

## Notes and License

- This repository presents an unrefereed preprint by Yuan Ao. AI systems—specifically **Gemini 4 Neon** (Antigravity), **GPT-6.3 Astra** (Codex), and **DeepSeek V4.1 Flash (1214)** (`dsh`)—assisted with proof drafting, independent verification passes, and Lean 4 formalization.
- **License:** Code in `lean/` and `diagnostics/` is released under the [MIT License](LICENSE); manuscript text in `manuscript/` and `README.md` is released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
