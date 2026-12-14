# Mathematics Research Archive

Working papers and research notes in number theory, with TeX sources, Lean certificates, and computational data.

[Modular forms](#modular-forms-and-hecke-operators) · [Partition congruences](#partitions-and-q-series) · [Quadratic forms](#quadratic-forms) · [Verification](#verification-and-reproducibility)

## Modular forms and Hecke operators

### Maeda's conjecture in level one: Finite certificates and transfer between Hecke indices

*Working paper · second draft, English edition · 14 December 2026*

[PDF](maeda/maeda-research-v2.pdf) · [TeX](maeda/maeda-research-v2.tex) · [Companion files](maeda/README.md) · [Earlier Japanese draft](maeda/archive/maeda-v2-japanese.pdf)

Finite-field certificates for the Hecke operator $T_2$ at 25 even weights from 14,002 to 14,050, with a transfer argument for $2\le n\le10^{15}$ at those weights. The general conjecture remains open.

### Zeros of Hecke-type Eisenstein series

*Research draft with Lean formalization · 14 December 2026*

[PDF](hecke-zeros/hecke-zeros.pdf) · [TeX](hecke-zeros/hecke-zeros.tex) · [Companion files](hecke-zeros/README.md) · [Lean source](hecke-zeros/Hecke.lean)

A formalization of zero clustering for Eisenstein series indexed by residue classes. At odd levels, finite accumulation points outside the proposed locus exist exactly at levels $N\ge 7$. The project also formalizes a spherical limit theorem and includes its own pinned Lean 4.24.0 and Mathlib dependencies.

## Partitions and q-series

### Parity patterns for regular partitions and powers of Euler's product

*Working paper · 14 December 2026*

[PDF](partition-parity/partition-parity.pdf) · [TeX](partition-parity/partition-parity.tex) · [Companion files](partition-parity/README.md)

An exact parity test at odd indices for 9-regular partitions, a positive-density result for 19-regular partitions, and an argument on odd coefficients in arithmetic progressions of powers of Euler's product.

### Elementary notes on eta-power parity and the Ramanujan congruence

*Research note · 14 December 2026*

[PDF](eta-powers/eta-powers.pdf) · [TeX](eta-powers/eta-powers.tex) · [Companion files](eta-powers/README.md)

Even progressions for powers of Euler's product, the literal prime-2 obstruction to Keith–Zanello's Conjecture B, and a Ramanujan congruence exercise. The prior prime-73 result is credited separately in the note.

## Quadratic forms

### Counting primitive representations by $x^2+216y^2$

*Research note · 14 December 2026*

[PDF](primitive-representations/primitive-representations.pdf) · [TeX](primitive-representations/primitive-representations.tex) · [Companion files](primitive-representations/README.md)

A lattice argument for the Ballantine–Merca–Radu formula. The note discusses prior work.

## Verification and reproducibility

Each manuscript's TeX source is self-contained. Build it with XeLaTeX twice to resolve references.

- **Shared certificates (Lean 4.21.0):** Run `bash check-lean.sh` from the repository root with [Elan](https://github.com/leanprover/elan) installed. Set `LEAN=/path/to/lean` to use an existing binary. See the [verification notes](verification/README.md) for the exact statements checked. The certificates do not formalize the manuscripts in full.
- **Hecke zeros (Lean 4.24.0):** This is a standalone Mathlib project. See its [build and audit instructions](hecke-zeros/README.md#verification).
- **Maeda computations:** The [companion files](maeda/README.md) describe how to replay the 25 finite-field certificates and include the inputs and logs.
- **Parity computations:** [Replay script](verification/replay_parity.py) for selected finite checks. [SHA-256 manifest](MANIFEST.sha256) for the repository files.

These manuscripts have not been refereed. Where used, assistance from Astra 6.3 is acknowledged in the manuscript's Scope and verification section. They make no claim of priority. No authorship or license statement is supplied with the drafts. The [original deposit](https://github.com/HikaruMatsuda/math/tree/b178dfbfdb4ecfdb6211fc02d061799e0c97f7c4) provides a fixed snapshot for reference.
