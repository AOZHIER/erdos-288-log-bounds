# P1 v3 verification record

The public entry points are [Statement.lean](../Erdos288/Statement.lean) and [Size.lean](../Erdos288/Size.lean). The [independent type check](StatementCheck.lean) uses Mathlib's `harmonic` directly. It requires no local divisibility, prime estimates, size bounds or additional order assumptions on the third coordinate.

## Local environment

- Windows x86-64, Lean and Lake 4.36.0, Lean revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
- Mathlib `v4.36.0`, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` from [the manifest](../lake-manifest.json).
- P1 v2 source at `de341cf` imported without changes at `a4a2c25`. The new local arithmetic is based on `bc9c392`. The release includes the later discrete size estimates and unconditional conclusions.

## Evidence

1. [Direct Lean checks](local-b.log) record incremental compilation of each changed module. These checks used cached external libraries and previously compiled P1 modules. The first compilation of the block lemmas preceded the exposure of three polynomial helpers for use by the series argument.
2. [Offline Lake build](build.log) records a separate source rebuild of all 20 P1 modules and the root. The workspace contained no prebuilt P1 modules. The Lean sources and `Audit.lean` were copied verbatim and checked for equality. For this run only, the package's Git dependency stanza was replaced in a staging directory by local Lake packages pointing `leanLibDir` at precompiled external library directories. The original default target and compiler options were retained. Only external dependencies were reused. The shipped Lake file retains its upstream Git requirement.
3. [Audit output](axioms.txt) covers 125 theorems and lemmas and 34 definitions. [The inventory check](check_audit.py) matches the requested declarations to source names and accepts only subsets of `propext`, `Classical.choice`, `Quot.sound`. The scan excludes the print directives in `Audit.lean`.
4. [Statement output](statements.txt) records the two unconditional signatures, their axiom dependencies and the definitions of `Solutions` and `harmonic`.
5. [Exact test output](finite.txt) comes from Python 3.12.10 and SymPy 1.14.0. It includes the new Vandermonde sum, the series term and mass recurrence for $7\le b\le56$ at sample indices, plus the previous arithmetic and symbolic checks. These tests cover only finite samples.

Use the [standard reproduction commands](../README.md#reproduce) with the pinned dependencies. A fresh online dependency checkout and a separate run on the offline desktop were not performed. This record concerns the singleton package only. The older repository-wide certificate library is outside its import graph.
