# Erdős #288 · The singleton interval

[中文数学证明（10 页）](Singleton.pdf) · [Typst source](Singleton.typ) · [Lean proof](SingletonInterval.lean) · [Printed theorem and axioms](checks/interval.txt)

There are only finitely many triples of positive integers $(A,b,c)$ satisfying

$$
A\le b,\qquad \sum_{i=A}^{b}\frac1i+\frac1c\in\mathbb Z.
$$

The interval may be a singleton. When $A\le c\le b$, both occurrences of $1/c$ count. The theorem gives finiteness without identifying the last solution.

## Correspondence with the problem statement

The [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/288.lean) by The Formal Conjectures Authors (Apache-2.0) uses positive integer endpoints and a positive integer sum. The proof here uses the [P1 v3 theorem](../erdos288-singleton/Erdos288/Statement.lean) and Mathlib. It imports no conjecture declarations.

- `interval_sum` identifies the closed interval sum with $H_b-H_{A-1}$.
- `encode_bij` proves a bijection of the solution sets via $((A,b),c)\mapsto(A-1,b,c)$. The inverse uses $A=x+1$. Positivity of the sum recovers the positive integer witness.
- `Erdos288.erdos_288.variants.i2_card_eq_1` proves the singleton variant in the original notation.

The Chinese exposition follows the work of Ao Yuan and Qikai Gao. It uses asymptotic estimates in section 8 and a 2-adic valuation argument in section 9. The formal check covers the Lean declarations. The exposition and formalization were prepared with AI assistance.

## Verification and replay

On 2026-12-23 the [local rebuild](checks/build.txt) used [Lean 4.36.0](checks/version.txt) and cached external dependencies as described in the [P1 replay notes](../erdos288-singleton/checks/REPLAY.md). The [inventory](checks/inventory.txt) covers [159 P1 declarations](checks/audit.txt). See the [original signatures](checks/types.txt), [three additional theorems](checks/interval.txt), [kernel replay of 20 library modules and the interval proof](checks/kernel.txt), and [finite diagnostic tests](checks/finite.txt). Replay uses the same Lean kernel and trusts imported dependencies.

From the repository root with the pinned dependencies available, run

```sh
cd erdos288-singleton
lake --no-cache --wfail build
lake env lean -E warning checks/StatementCheck.lean
lake env lean -E warning Audit.lean > .lake/interval-audit.txt
python -B checks/check_audit.py .lake/interval-audit.txt
lake env lean -E warning ../singleton-interval/SingletonInterval.lean
```

For kernel replay of the additional file, copy it into the project root of a disposable checkout and run the following from that directory.

```sh
lake env lean -E warning -o .lake/build/lib/lean/SingletonInterval.olean SingletonInterval.lean
lake env leanchecker -v SingletonInterval
```
