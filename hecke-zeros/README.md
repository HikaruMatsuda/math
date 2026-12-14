# Zeros of Hecke-Type Eisenstein Series

[English paper (PDF)](hecke-zeros.pdf) · [TeX source](hecke-zeros.tex) · [日本語の解説](README.ja.md)

This project studies zeros of residue-class Eisenstein series as the even weight tends to infinity. In the closed modular fundamental region, finite limiting points are exactly the points where two denominators from the same residue class tie for shortest, with vectors counted up to sign. At odd levels, finite limiting points outside the locus suggested in [Carrillo Santana, Cornelissen, and Ringeling, §9(vi)](https://arxiv.org/abs/2509.16108v3) exist exactly for levels $N\ge 7$.

| Lean theorem | Statement |
| --- | --- |
| `Hecke.limit_iff`, `Hecke.finiteLimit` | Exact finite locus and uniform two-sided approximation on compact subsets. |
| `Hecke.counterexample_iff`, `Hecke.oddArc` | Sharp odd-level threshold and $O(1/k)$ approximation along the exceptional arc. |
| `Hecke.levelSeven` | Interior zeros for label $(7,3,2)$ approach $(2+6i)/5$. |
| `Hecke.levelOneLimit`, `Hecke.noEuclideanLimit`, `Hecke.sphericalLimit` | Global Euclidean and chordal limit statements. |

## Verification

The standalone project pins Lean and Mathlib to v4.24.0. With Elan and Git, run from this folder:

```sh
lake exe cache get
lake build Hecke
lake env lean Audit.lean
```

The cache step is optional. See [the formal proofs](Hecke.lean), [the axiom audit](Audit.lean), and [the supplied verification transcript](verification.txt). The transcript records a successful build and the standard Lean axioms used by 17 declarations. The paper describes the formalized results and their proof structure; the manuscript itself is not a Lean artifact.

To rebuild the PDF from TeX, run `xelatex hecke-zeros.tex` twice.
