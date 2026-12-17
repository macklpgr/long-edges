# Long edges in CAT(0) spaces

Mack Grenfell · 16 December 2026

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [Dependencies](DEPENDENCIES.md) · [Lean coverage](lean/README.md) · [Finite checks](evidence/examples.txt) · [Citation](#citation)

Map the vertices of a finite regular graph into a CAT(0) space. Divide the mean edge length by twice the largest mean distance between two independent vertices drawn from a common law. How large can this ratio be when the norm ρ of normalized adjacency off the constants tends to zero?

The sharp limiting supremum is **1/√2**. Every sequence with ρ → 0 and girth tending to infinity attains it asymptotically, while complete graphs tend to 1/2. Both conclusions also hold for Ptolemaic pseudometrics. In each fixed geometric dimension d ≥ 2 the limiting supremum is strictly below √(d/(2d+2)). In dimension two it lies strictly between 0.56990324 and 1/√3.

These examples refute both geometric bounds proposed in [Tomar, §10.2](https://hexagonmath.org/pdf/2612.00226v5#page=57). [Zhou’s Problem 8.1](https://arxiv.org/pdf/2611.38525v3#page=147) concerns prices of actual spectral points. The constructions here give no such prices. Section 19 gives a **conditional** separation for the exponent per edge when ρ ≤ 1/3 + 10⁻⁸. Proposition 27 uses duality and a mass bound over all fields, with geometric price hypotheses only over prime fields. A ten-segment comparison replaces the convex patch law H9.

The dimension bound applies to every compact subset of the target. Completeness is optional. The argument for open subsets in §11 also covers targets that fail local completeness.

## Reading the proof

| Question | Where to look |
| --- | --- |
| How small can an example be? | [§2](paper/example.tex) realizes the companion manuscript’s 27-vertex Schläfli example in dimension two. Its ratio is at least 72/(120+5√2), above the normalized maximum-cut SDP of 9/16. |
| Where does 1/√2 come from? | [§3](paper/mixing.tex) uses Ptolemy on two independent edges. [§§4–7](paper/polar.tex) assemble one cone from local hyperbolic models. [§8](paper/kernels.tex) applies this to signed path products, and [§9](paper/signs.tex) treats local cut tests. |
| What forces a strict gap in fixed dimension? | [§§10–16](paper/fixed.tex) compare ball intersections on matchings and study near equality in Jung’s inequality. Lemma 24 uses a common center to transport a homology class along chains of short steps. |
| What if the edges or tests change? | [§17](paper/weighted.tex) allows weighted edges with vanishing rectangular discrepancy. [§18](paper/support.tex) gives the limiting constants when one tests only laws of bounded support. |

The Schläfli example and the signed energy estimate in §18 are shared with *When three blocks determine the asymptotic rank of a graph tensor*. Both arguments are included here. The sharp limit and the strict fixed-dimensional bound are independent of the companion manuscript.

## Reproduce

From this directory run the following with pdfLaTeX, the AMS and Palatino packages, Helvetica, mathtools, microtype, booktabs, TikZ, geometry, fancyhdr, xcolor and hyperref. [The build](scripts/build.sh) copies only the TeX inputs to a temporary directory, runs three passes with shell escape off and replaces the supplied PDF. The two figures are TeX inputs. The recorded build used pdfTeX 1.40.29. Different installations can change line breaks and PDF bytes.

```sh
shasum -a 256 -c SHA256SUMS
sh scripts/build.sh
```

For the exact finite checks, use Python 3.10 or later. The recorded run used CPython 3.10.9. The [runner](checks/run.py) checks the dependency versions, script hashes and full output against [the transcript](evidence/examples.txt).

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r checks/requirements.txt
python3 -B checks/run.py
```

The six checks cover [quadrangles](checks/schlafli.py), [slab feasibility and the star link](checks/polar.py), [sign moments](checks/signs.py), [scalar inequalities and the radius margin](checks/constants.py), [oriented chain identities in dimensions 2–9](checks/chains.py) and [all 1,024 endpoint sums of the ten segments](checks/octahedron.py). They test finite examples and algebraic identities. They do not establish the general proofs or the spectral hypotheses.

For the full [verification](scripts/verify.sh), use the original distribution before rebuilding its PDF. Follow the [Lean setup](lean/README.md) for Lean 4.24.0 and a pinned, compiled Mathlib checkout. Keep the Python environment active and set `MATHLIB_ROOT` as described there.

```sh
sh scripts/verify.sh
```

The 18 Lean modules check the basic upper bound, Theorem 5 through ρ ≤ 1/3, edge concentration, sampling and selected geometric calculations. The [replay](lean/replay.py) rebuilds every local module and checks the reported axioms against a whitelist. The wrapper compares the [transcript](evidence/lean.txt) apart from the platform line. Proposition 7, the polar construction, topology, limiting arguments and tensor application are hand proofs.

## Preprint status and disclosure

This primarily AI-generated preprint has not been peer reviewed. AI systems contributed to the mathematics, writing, verification code and critical review. No independent human verification or priority is claimed.

## Citation

[Mack Grenfell](https://orcid.org/0009-0009-6690-5121) (contributor). *Long edges in CAT(0) spaces*. Preprint, 2026. [GitHub release v1](https://github.com/macklpgr/long-edges/releases/tag/v1).

The text is primarily AI-generated. The [citation file](CITATION.cff) lists names for contributor credit only.

[Source and checks at `dc3705182d82`](https://github.com/macklpgr/long-edges/tree/dc3705182d827da8b2cbd30ac2b198182a9b0601) · [Original release PDF](https://github.com/macklpgr/long-edges/releases/download/v1/long-edges.pdf)

SHA-256 of the release PDF

`d6d277527e1424a46ba7dc03ca97fd23a5badebd059737d8c6170077565af64f`
