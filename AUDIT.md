# Verification Inventory & Formalization Boundary (`v0.1.0`–`v0.4.0`)

**Updated:** 25 December 2026 (`v0.4.0`).  
**Lean Toolchain:** Lean `v4.36.0`, Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (pinned in [`lean/lean-toolchain`](lean/lean-toolchain) and [`erdos288-singleton/lean-toolchain`](erdos288-singleton/lean-toolchain)).

---

## 1. Full Lean 4 Proof of Ineffective Singleton Finiteness (`v0.3.0` / `v0.3.1`)

The standalone packages [`erdos288-singleton/`](erdos288-singleton/README.md) and [`singleton-interval/`](singleton-interval/README.md) provide a **complete, unconditional, zero-`sorry` Lean 4.36.0 proof** of **ineffective** singleton finiteness and exponential separation ($\exp(-0.99\,b)$) for the $+1/c$ equation $H_b - H_x + 1/c \in \mathbb{Z}$ ($0 \le x < b$, $c \ge 1$, unrestricted $c$), using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Package | Main Audited Declarations | Audited Count | Replay / Evidence |
|---|---|---:|---|
| [`erdos288-singleton/`](erdos288-singleton/Erdos288/Statement.lean) | `Erdos288.SingletonForm.singleton_finite_harmonic`, `Erdos288.SingletonForm.separation_harmonic` | **159** declarations (`Audit.lean`) | [`checks/axioms.txt`](erdos288-singleton/checks/axioms.txt), [`checks/statements.txt`](erdos288-singleton/checks/statements.txt), [`checks/REPLAY.md`](erdos288-singleton/checks/REPLAY.md) |
| [`singleton-interval/`](singleton-interval/SingletonInterval.lean) | `Erdos288.IntervalAudit.interval_sum`, `Erdos288.IntervalAudit.encode_bij`, `Erdos288.erdos_288.variants.i2_card_eq_1` | **3** theorems + kernel replay of 20 library modules | [`checks/interval.txt`](singleton-interval/checks/interval.txt), [`checks/kernel.txt`](singleton-interval/checks/kernel.txt), [`checks/build.txt`](singleton-interval/checks/build.txt) |

---

## 2. Exact Zero-Floating-Point Verification of Complete Classification (`v0.4.0`)

The `v0.4.0` journal manuscript [`manuscript/singleton-complete-classification.tex`](manuscript/singleton-complete-classification.tex) upgrades the `v0.3.0`/`v0.3.1` ineffective $+1/c$ result to:
- **Row $\mathrm{II}_0$** (sixth fractional-part prime zone $t \in (2/7, 1/3)$ for $j\ge 1$),
- sharper asymptotic constant $\kappa_* = 0.98127253\dots$,
- **explicit unconditional threshold $b \ge 29{,}050{,}000$** ($\|H_b - H_x\| > \exp(-0.982\,b)$, using only two-sided Büthe 2018 Thm. 2 and Dusart 2018 Thm. 4.2, no RH),
- exponential rational-target separation (Corollary 1.2),
- effective finiteness $b < 29{,}050{,}000$ for **both signs $\pm 1/c$** (Theorem 2), and
- **complete unconditional classification over all $\mathbb{N}$** (Theorem 3: 6 solutions for $+1/c$, 3 nontrivial for $-1/c$).

Every finite arithmetic certificate, all 168 six-zone affine vertices, the two-regime pure-`Fraction` analytic closure at $b_0 = 29{,}050{,}000$, exact enumeration for $1\le b\le 500$, exact prime-product lower bound for $490\le b\le 10{,}000$, exhaustive 64-bit integer-interval sorting sieve ($S=2^{58}$) + exact `Fraction` Euler–Maclaurin + $\operatorname{atanh}$ elimination over $490\le b\le 30{,}000{,}000$ ($13{,}286$ survivors), and SymPy symbolic identities are independently verified by:
- Script: [`diagnostics/verify_e288_singleton_complete.py`](diagnostics/verify_e288_singleton_complete.py)
- Verbatim log: [`logs/singleton_complete_verification_20261225.log`](logs/singleton_complete_verification_20261225.log) (**EXIT 0**, `PASS_TIER_3`, ~2.35s sieve+cert)
- SHA-256 manifest: [`logs/v0.4.0_SHA256SUMS.txt`](logs/v0.4.0_SHA256SUMS.txt)

---

## 3. Earlier Lean 4 Core Modules (`lean/`, `v0.1.0`–`v0.2.0`, 134 Checked Declarations)

Every declaration audited in [`logs/v0.2.0_axioms.txt`](logs/v0.2.0_axioms.txt) builds with **exit code 0**, **zero `sorry`**, **zero `admit`**, **zero custom `axiom`**, **zero `native_decide`**, **zero `unsafe`**, and depends exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` or subsets thereof).

| Audit Script | Module(s) | Checked Decls | Coverage | Logs |
|---|---|---:|---|---|
| [`R1CoreAxiomCheck.lean`](lean/R1CoreAxiomCheck.lean) | [`R1Core.lean`](lean/Erdos288/R1Core.lean), [`R1AnalyticCore.lean`](lean/Erdos288/R1AnalyticCore.lean) | **32** | `v0.1.0-preprint` core: two-sign `S1` divisibility chain, signed prime-square congruence, moment pigeonhole, interval-pair deduplication, $D\mid M\mid D\binom{\cdot}{\cdot}$, overlap & unrestricted-position singleton obstructions, Lagrange denominator & Wronskian ladder | [`r1_lean_build.log`](logs/r1_lean_build.log)<br>[`r1_lean_axioms.log`](logs/r1_lean_axioms.log) |
| [`V84CoreAxiomCheck.lean`](lean/V84CoreAxiomCheck.lean) | [`V84Core.lean`](lean/Erdos288/V84Core.lean) | **15** | Three known solutions, $h=2$ parabola $U^2=4V+1$, $h=3$ cubic $27P_3^2=(P_3'+1)(P_3'-2)^2$, $b=2^k$ 2-adic nesting, AP $p^2$-CRT shift collision, and corrected Cauchy–Schwarz shift-collision bounds | [`v84_lean_build.log`](logs/v84_lean_build.log)<br>[`v84_lean_axioms.log`](logs/v84_lean_axioms.log) |
| [`DividedDiffCertAxiomCheck.lean`](lean/DividedDiffCertAxiomCheck.lean) | [`DividedDiffCert.lean`](lean/Erdos288/DividedDiffCert.lean) | **17** | [`sixteenth-to-44.md`](manuscript/sixteenth-to-44.md) & [`verify_1_44.py`](diagnostics/verify_1_44.py) engine: strict monotonicity of $k_p$, prime-count lower bound (4), Step 0 pair bound, general $k$-point divided-difference identities for $1, 1/t, 1/t^2$, complete `eval_cluster_exact` soundness, and asymptotic $k=3$ bounds $8L_{\mathrm{dd}}\le\Delta^3$ and $2W_+\le\Delta$ | [`divided_diff_build.log`](logs/divided_diff_build.log)<br>[`divided_diff_axioms.log`](logs/divided_diff_axioms.log) |
| [`MultiplicityPadicAxiomCheck.lean`](lean/MultiplicityPadicAxiomCheck.lean) | [`MultiplicityPadic.lean`](lean/Erdos288/MultiplicityPadic.lean) | **16** | **Complete end-to-end Tier 3 proof of [`multiplicity-padic.md`](manuscript/multiplicity-padic.md) (E1-J5)**: Legendre factorial bound, Bernoulli $B_k(1/2)/k!$ convolution, $p$-adic bounds & leading term $-1\pmod p$ for $\Phi=\exp(S_*)$, mod-$p$ lower-triangular non-singularity, transfer to any characteristic-0 field (incl. $\mathbb C$), and Bertrand's postulate closing $J_0(d)\le d(p-2)<2d^2$ | [`multiplicity_padic_build.log`](logs/multiplicity_padic_build.log)<br>[`multiplicity_padic_axioms.log`](logs/multiplicity_padic_axioms.log) |
| [`MultiEndpointCoreAxiomCheck.lean`](lean/MultiEndpointCoreAxiomCheck.lean) | [`MultiEndpointCore.lean`](lean/Erdos288/MultiEndpointCore.lean) | **26** | [`multiendpoint.md`](manuscript/multiendpoint.md) core: harmonic-log comparison, 4-endpoint gap, same-slope subtuple/quotient induction, complex trace-Hankel principal minor $(\det V_k)^2\prod d_a\ne 0$, embedding rank preservation, weighted box bounds $q_i\le K+2$, binomial $\ell^1=1$, Leibniz/Wronskian margins, 5-column determinant margin, zero-amplification monic division $\|S_0\|_\infty\le 2\|Q\|_\infty$, and unit-upper-triangular bridge to `MultiplicityPadic` | [`multiendpoint_core_build.log`](logs/multiendpoint_core_build.log)<br>[`multiendpoint_core_axioms.log`](logs/multiendpoint_core_axioms.log) |
| [`SingletonLinearFormCoreAxiomCheck.lean`](lean/SingletonLinearFormCoreAxiomCheck.lean) | [`SingletonLinearFormCore.lean`](lean/Erdos288/SingletonLinearFormCore.lean) | **28** | [`singleton-linear-form.md`](manuscript/singleton-linear-form.md) core: linear-form contradiction ($a\ge 70$), $3a<x<b$ distance bound, Corollary B arithmetic reductions, Vandermonde harmonic clearing, universal 5-zone affine residue tables, full $\mathbb Z$ generalized Lucas theorem (7), full $\mathbb Z$ mod-$p^2$ first-order lift (9), high-order difference & shared-block partition vanishing, §6 large-prime pairing, §7 derivative root & $|F'|<24$, and §8 vertical-contour pointwise decay | [`singleton_form_build.log`](logs/singleton_form_build.log)<br>[`singleton_form_axioms.log`](logs/singleton_form_axioms.log) |

---

## 4. Honest Boundary of Kernel Verification

1. **Fully end-to-end certified in Lean 4.36.0 (Tier 3)**:
   - Unconditional **ineffective** singleton finiteness and exponential separation ($\exp(-0.99b)$) for $H_b - H_x + 1/c \in \mathbb{Z}$ (`erdos288-singleton/Erdos288/Statement.lean` + Formal Conjectures closed-interval variant `singleton-interval/SingletonInterval.lean`, `v0.3.0`/`v0.3.1`).
   - Complete $A=0$ formal quadratic vanishing-order bound $J_0(d)\le d(p-2)<2d^2$ over any characteristic-0 field (including $\mathbb C$) in [`lean/Erdos288/MultiplicityPadic.lean`](lean/Erdos288/MultiplicityPadic.lean).
2. **Paper proofs + exact zero-floating-point Python/`Fraction`/SymPy verification (not yet end-to-end in Lean)**:
   - **`v0.4.0` Complete Classification ([`manuscript/singleton-complete-classification.tex`](manuscript/singleton-complete-classification.tex))**: Row $\mathrm{II}_0$, sharper $\kappa_*=0.98127\dots$, explicit two-regime Chebyshev closure for $b\ge 29{,}050{,}000$ (relying on published unconditional theorems of Robbins 1955, Rosser–Schoenfeld 1962, Büthe 2018 Thm. 2, and Dusart 2018 Thm. 4.2), exponential rational-target Corollary 1.2, minus-sign $-1/c$ ($b-x\ge 2$), real-part $\arctan$ integral proof, and complete classification Theorem 3 over all $\mathbb{N}$ via the 30M integer-interval sorting sieve are proved on paper and verified by [`diagnostics/verify_e288_singleton_complete.py`](diagnostics/verify_e288_singleton_complete.py) (`PASS_TIER_3`), not yet formalized end-to-end in Lean.
   - [`manuscript/multiendpoint.md`](manuscript/multiendpoint.md), [`manuscript/interpolation-separation.md`](manuscript/interpolation-separation.md), [`manuscript/preprint.md`](manuscript/preprint.md), [`manuscript/effective-constants.md`](manuscript/effective-constants.md), and [`manuscript/sixteenth-to-44.md`](manuscript/sixteenth-to-44.md): Global asymptotic counting bounds, growing-total finiteness, and the 85 exact prime-cluster segments remain paper + exact Python proofs supported by the Lean core modules above.
3. **Open problem**: Unconditional finiteness of Erdős #288 for two arbitrary variable-length harmonic intervals ($h\ge 2$) is **not proved** in either manuscript or Lean form. No RH or GRH assumption is used anywhere.
