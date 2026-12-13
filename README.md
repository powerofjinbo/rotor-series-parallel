# Positive correlations in series-parallel O(n) rotor networks

Jinbo Zhang · University of California, Irvine

[Research note and references (16 pages)](paper.pdf) · [Lean supplement](submission/Solution.lean) · [Local verification output](check_output.txt) · [Work log](log.md)

This is a **partial analytic result** for [Physics Commons PC-621](https://openrsi.foundation/openrsi-physics/#commons/p/PC-621). The complete second Griffiths inequality for invariant monomials is still open here.

## What the paper proves

For any integer $n\ge 3$ and any finite ferromagnetic classical $O(n)$ model on a graph without a $K_4$ minor, the covariance of **any two powers of individual bonds** is nonnegative. Include observed nonedges in the graph with zero coupling. The two bonds may coincide. With positive couplings and positive powers the inequality is strict exactly within a block.

- Theorem A permits finite nonnegative sums of normalized Gegenbauer polynomials as the two tests. It extends to weights with summable nonnegative coefficients in $u=(1+t)/2$, where $t$ is a bond dot product, and to arbitrary unobserved networks attached at a vertex or along an edge, with disjoint interiors. See page 2 for the precise hypotheses.
- Theorem B allows products of powers on **disjoint sets of edges on a common simple cycle** in each shared nontrivial block of the series-parallel graph with Gibbs weights. Chords are allowed. There is no restriction on bridges.
- Products of **shifted** powers have nonnegative covariance on the base graph even with overlaps, by the argument on page 13.

The method separates unmarked kernels from inserted tests. A beta integral and a variance estimate give closure of ultra log-concave coefficients under spherical convolution. A matrix theorem then moves the order argument to the harmonic labels. Complex unit poles give a separate positivity theorem for arbitrary two-terminal attachments. The linear case in dimension four addresses the series-parallel application discussed after [Tomar, Conjecture 4.11](https://hexagonmath.org/pdf/2611.01234v1) without settling the conjecture about zeros.

## Reproduce the checks

The registered checker targets the full problem. The gated package was unavailable locally. This submission requests review of the written result. The file in `submission/` contains the auxiliary formal proofs. It neither imports the task's statement nor purports to solve it.

With Python 3.12.16, standard library only, run from this repository.

```sh
sha256sum -c SHA256SUMS
python -I formal/assemble.py
python -I tests/exact.py
python -I tests/pentagon.py
python -I tests/harmonic.py
```

The assembly check compares the single Lean file to the modules byte for byte. Run the following with Lean 4.24.0 and a built Mathlib v4.24.0 checkout at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Set `MATHLIB_DIR` to the path of that checkout.

```sh
solution="$PWD/submission/Solution.lean"
(cd "$MATHLIB_DIR" && lake env lean "$solution")
```

The seven axiom reports should match [the local output](record/Solution.txt). The three Lean modules prove the integral estimate and local coefficient inequality under the stated identities, the finite matrix theorem for infinite power series, and the abstract countable-label path argument. The graph and spherical identifications, analytic input to the inequality, infinite matrix limit, attachments, mixing and strictness are written arguments. See page 15.

The exact regression tests compare 294 pairs of monomials against spherical Wick contractions, check 300 pairs of coefficient sequences and 31,752 minors, and exercise hidden complete graphs and a chorded pentagon. The last two scripts evaluate the latter graph with seven positive exponential couplings in dimension five. The four Taylor integrals match exactly by independent beta and harmonic calculations. A tail bound encloses the covariance in $[0.00269800403852168237,0.00269800403852168238]$. The examples are not needed for the proof.

[Typst source](paper/paper.typ) and [the diagram](paper/graphs.svg) are included. To rebuild, use `typst compile paper/paper.typ paper.pdf` with Typst 0.15.2 and Noto Sans, Libertinus Serif and DejaVu Sans Mono. Regenerating the diagram with [the plotting script](paper/figures.py) is optional and uses Matplotlib.

## Provenance

The paper lists the sources on page 16. In particular see Commons [#143](https://github.com/OpenRSI-Foundation/physics-commons/issues/143), [#259](https://github.com/OpenRSI-Foundation/physics-commons/issues/259), [#371](https://github.com/OpenRSI-Foundation/physics-commons/issues/371) and [#530](https://github.com/OpenRSI-Foundation/physics-commons/issues/530). The argument uses the harmonic insertion idea in #371 and is submitted only to PC-621.

OpenAI Codex (GPT-6) performed the autonomous derivation, verification, programming and writing under the contributor's direction. [Redacted development and verification records](trace/README.md) are included. Original code is distributed under [Apache 2.0](LICENSE). Original text, diagrams and data are distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
