# Erdős–Graham #288 · A single extra reciprocal

**Ao Yuan (袁奥) and Qikai Gao (高祺凯)** · [中文研究稿](paper.md) · [Lean statements](Erdos288/Statement.lean) · [Axiom report](checks/axioms.txt)

研究对象是满足下式的自然数三元组，允许 $c$ 出现在左区间内。

$$
0\le x<b,\qquad c\ge1,\qquad H_b-H_x+1/c\in\mathbb Z,\qquad
H_n=\sum_{j=1}^{n}\frac1j.
$$

**P1 v3 · 2026-12-22**　全范围单项有限性和指数分离均有无条件 Lean 证明。直接核对 [Mathlib 版定理](Erdos288/Statement.lean) 和 [独立签名检查](checks/StatementCheck.lean)。允许 $x=0$，也允许 $c\le b$。有限性没有给出最后一解，也未涵盖任意长度的第二个区间。

## Main declarations

Import `Erdos288` and open `Erdos288.SingletonForm`. Both statements below use Mathlib’s rational harmonic numbers.

| Declaration | Quantifiers and conclusion |
|---|---|
| [singleton_finite_harmonic](Erdos288/Statement.lean) | The set of triples $(x,b,c)\in\mathbb N^3$ with $x<b$, $1\le c$ and $H_b-H_x+1/c\in\mathbb Z$ is finite. |
| [separation_harmonic](Erdos288/Statement.lean) | For all sufficiently large natural $b$, every $0\le x<b$ and every integer $m$ satisfy $\lvert H_b-H_x-m\rvert>\exp(-0.99b)$. |

The original [solution set](Erdos288/Finiteness.lean) and the new [unconditional theorem](Erdos288/Size.lean) use the same definition. `harmonicRat_eq_harmonic` proves the change of notation. Neither theorem takes a mathematical hypothesis. The general two-interval problem remains outside the scope of this package.

## Proof map

| Files | Checked step |
|---|---|
| [Finiteness](Erdos288/Finiteness.lean), [PrimeBounds](Erdos288/PrimeBounds.lean), [Bands](Erdos288/Bands.lean) | Dyadic reduction, finite bounded sets, prime supply via Mathlib's prime number theorem, bounds on the LCM and common factor. |
| [Assembly](Erdos288/Assembly.lean), [Local](Erdos288/Local.lean), [Cancellation](Erdos288/Cancellation.lean) | Explicit $Q,P,I$, integer $DP$, residue cancellation and the reduction used in v2. |
| [Selected](Erdos288/Selected.lean), [Digits](Erdos288/Digits.lean), [Blocks](Erdos288/Blocks.lean) | Five prime bands, carries, the first-order lift and vanishing of padded and truncated block sums. |
| [Clearing](Erdos288/Clearing.lean), [LocalProof](Erdos288/LocalProof.lean) | For $b\ge224000224$ every required prime power divides both $Q$ and $DP$, including the branch $p>3a$. |
| [PositiveQ](Erdos288/PositiveQ.lean), [QBound](Erdos288/QBound.lean) | Two Vandermonde convolutions give a sum of nonnegative integers and an upper bound for $Q$. |
| [Series](Erdos288/Series.lean), [Peak](Erdos288/Peak.lean) | Exact rational-function identity, convergence to $I$, and monotonicity of the weighted summands outside the peak interval. |
| [BinomialBounds](Erdos288/BinomialBounds.lean), [Constants](Erdos288/Constants.lean), [Size](Erdos288/Size.lean) | Binomial estimates and rational certificates for exponentials. A telescoping majorant bounds the entire series. All three size inequalities hold when $a=\lfloor b/7\rfloor\ge10^{12}$. |

The displayed cutoffs apply to intermediate estimates. The final argument still uses eventual bounds from the prime number theorem. The Lean proof uses a discrete argument for the estimates in §§7–8. It makes no claim of verifying the manuscript's contour argument line by line.

## Dyadic argument

Write $S(x,b)=H_b-H_x$. Call a rational *odd-denominator* if its reduced denominator is odd. Removing odd indices gives

$$
S(x,b)=S(\lfloor x/2\rfloor,\lfloor b/2\rfloor)/2+R,
$$

where $R$ has odd denominator. For $x<b$, if $cS(x,b)/2$ has odd denominator then $c$ is even. Indeed, multiplying by two and subtracting $cR$ gives the same premise for the halved interval. When the halved interval is empty, the original interval consists of one odd integer, which proves the assertion.

Now suppose $c\ge1$ and $cS(x,b)$ has odd denominator. If the halved interval is nonempty, subtracting $cR$ and applying the preceding assertion shows that $c$ is even. Apply induction to the halved interval with multiplier $c/2$. Its length is less than $c$, so the original length is at most $2(c-1)+1$. The base case has length one. For a solution, $cS=cm-1$ is integral.

In the large-start region with $b\ge490$ we have $0<S<0.9$, so integrality forces $c<10$. The length bound then gives $b/x<3/2$ and $S\le\log(b/x)<1/2$. Both $c=1$ and $c\ge2$ are impossible. This proof replaces the large-start prime argument of the manuscript in the Lean development.

## Reproduce

Use the included Lean toolchain and Lake manifest. With the pinned Mathlib cache available, run the following commands from this directory.

```sh
lake exe cache get
lake build Erdos288
lake env lean -E warning checks/StatementCheck.lean
lake env lean -E warning Audit.lean
python -B checks/check_audit.py
python -B checks/verify_e288_singleton_form.py --symbolic
```

Omit cache setup if dependencies are already installed. The Python audit checks the shipped transcript by default. To check a fresh transcript, save the full UTF-8 output of the audit command to a file and pass its path to `checks/check_audit.py`. The final command requires SymPy. The [finite tests](checks/finite.txt) are independent diagnostics. The Lean proofs have no Python dependency.

See [local build evidence](checks/REPLAY.md), the [axiom transcript](checks/axioms.txt) and [statement checks](checks/statements.txt). The source archive includes a SHA-256 manifest.

## Attribution

The [manuscript](paper.md) records the authors' contributions and research context. AI tools assisted with mathematical development, drafting, review, code and formalization. Codex assisted with the dyadic reduction, local and analytic estimates, discrete proofs of the size bounds, Lean integration and packaging. The authors retain responsibility for review and publication decisions.
