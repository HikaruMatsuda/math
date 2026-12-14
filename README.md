# Modular forms, Hecke operators, and partition parity

English research drafts and reproducibility material. The notes were prepared with AI assistance. They have not been refereed; they do not assert priority or a proof of Maeda's conjecture in all weights.

## Manuscripts

| Draft | Scope |
| --- | --- |
| [Maeda: finite certificates and index transfer](maeda/maeda-research-v2.pdf) | Level one, even weights 14,002–14,050; finite certificates with an index transfer through 10^15, and partial general results. |
| [Partition parity](partition-parity/partition-parity.pdf) | The Keith–Zanello parity questions for 9- and 19-regular partitions and prime-modulus eta-power progressions. |
| [Elementary eta-power congruences](eta-powers/eta-powers.pdf) | Keith–Zanello A, the literal prime-2 obstruction to B, and an elementary Ramanujan congruence exercise. The stronger prime-73 refutation has prior published online materials and is excluded as a new claim. |
| [Primitive representations by x² + 216y²](primitive-representations/primitive-representations.pdf) | An alternative argument for Ballantine–Merca–Radu's formula, with the prior online attempt acknowledged. |

Each project has its own folder, with TeX sources adjacent to the PDFs. The top-level `Lean/` directory contains cross-project certificates. No license or public authorship statement is supplied with these drafts.

## Run the Lean certificates

With [elan](https://github.com/leanprover/elan) installed, run from this directory:

```sh
bash check-lean.sh
```

The toolchain is pinned to Lean 4.21.0. The script checks each source as a standalone file. Set `LEAN=/path/to/lean` to use an already downloaded binary. See [verification scope](verification/README.md); a finite or conditional certificate is not a formalization of the full argument in the corresponding manuscript.

## Replay the large-weight Maeda computation

```sh
cd maeda
python3 -m pip install -r requirements.txt
python3 verify_large.py 14002
python3 verify_large.py
```

The second command replays all 25 finite-field certificates using the independent coefficient/matrix implementation. Logs and certificate inputs are included; the factor degrees are not assumed to be kernel-derived from the Hecke matrices.

[Archive](maeda/archive/) retains the earlier Japanese Maeda v2 draft and its exact source packet, including auxiliary results not restated in the English paper. `verification/replay_parity.py` reproduces finite checks for the odd-indexed (b_9) formula, the prime-2 witness table, and the Ramanujan congruence exercise.
