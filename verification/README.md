# Verification scope

- **MaedaLarge**: checks the combinatorial conditions on the listed factor-degree inputs (possible component degrees, block sizes, a suitable prime cycle, and an odd permutation), and the integer bound used in the Eisenstein argument. The Hecke matrices, finite-field factorization, Jordan's theorem, and analytic/formal modular-form prerequisites are outside Lean.
- **Maeda30 and Maeda36**: exact arithmetic of finite q-jets and explicit low-weight matrices and auxiliary congruences. Their identification with the mathematical spaces uses pencil-and-paper results.
- **Odd128 and TwoSlopes**: finite residue/jet calculations and abstract deductions from valuation hypotheses, not a full theorem on all Hecke operators.
- **Partition19Certificate**: independently computes the finite parity check for the example p=31 through the stated cutoff. The link to modular forms and the use of Sturm's theorem remain in the written proof.
- **ParityCertificates**: the literal prime-2 obstruction for all odd eta exponents, the arithmetic implication and base construction for Conjecture A conditional on the modular lift and Hecke annihilation, the coefficient-level equivalence for b19, and abstract Hecke support/descent and periodicity lemmas. The modularity and the Eisenstein, Serre, Chebotarev, Jacobi, and Galois-representation inputs of the manuscripts are outside this Lean development.

- **SmallCases**: kernel-checked finite witness table for the literal (p=2) obstruction, the small primes and multiplicative orders in the (	au) exercise, and exact sample representation counts. Identification of the finite eta jets with the periodic infinite-coefficient observation is given in the manuscript.

The release check logs record a complete Lean run, a fresh independent replay of the first large Maeda weight (14,002), and a pure-Python finite replay for the parity exercise notes. The historical `maeda/data/` logs retain the wider runs; the fresh Python smoke test was not a rerun of all 25 weights.
