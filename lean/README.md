# Lean proof guide

Run all commands from the folder containing the paper, checks and lean directories. The replay needs Python 3.10 or later, Git, Lean 4.24.0 and the compiled Mathlib release at commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. An existing clean checkout with its dependency checkouts and compiled objects is enough. For a fresh install using Elan, use the following.

```
elan toolchain install leanprover/lean4:v4.24.0
git clone --depth 1 --branch v4.24.0 https://github.com/leanprover-community/mathlib4.git mathlib
export MATHLIB_ROOT="$PWD/mathlib"
(
  cd "$MATHLIB_ROOT" && lake exe cache get
)
python3 -B lean/replay.py
```

With a standalone Lean installation, export `LEAN4_ROOT` pointing to the directory containing `bin/lean`. If that variable is absent the runner invokes `lean` from the path, with the supplied [toolchain](lean-toolchain) active.

[replay.py](replay.py) verifies the Lean version and commit, Mathlib commit, transitive revisions in its Lake manifest and clean tracked files of these checkouts. It builds the local files from source in an empty temporary directory with one thread, no implicit variables and warnings as errors. Every printed dependency report must name only standard Lean axioms. All reports in [the recorded run](../evidence/lean.txt) used `propext`, `Classical.choice` and `Quot.sound`. The first line of the log is platform-dependent. This run trusts the Lean binary, the imported compiled libraries and the ordinary Lean kernel. It does not rebuild those dependencies.

## What the statements say

All names below are in `LongEdges`. Laws are finite nonnegative real weights of sum one. The edge law has marginal μ and is invariant under reversal. A `Rows` witness supplies nonnegative transition probabilities Pᵢⱼ with row sums one and edge weights μᵢPᵢⱼ = μⱼPⱼᵢ. The paper restricts to the support of μ when asserting strictness.

Passing from a **squared** contraction to a Rayleigh bound requires **ρ ≥ 0** separately. For example the walk swapping two vertices satisfies the squared inequality at −1, yet its operator norm is 1. The graph bounds and Theorem 5 assume the budget for **every** probability law and use a nonnegative symmetric table with zero diagonal satisfying Ptolemy's inequality. No triangle inequality is used in these Lean estimates. Proposition 7 needs it in both short-pair arguments.

* [Regular](Regular.lean) constructs a walk from a symmetric nonnegative matrix A of positive constant row sum k. The `Radius` assumption is ‖(A/k)f‖₂² ≤ ρ²‖f‖₂² whenever ∑f = 0. For a regular simple graph, A is the usual adjacency matrix. The code proves that the oriented mean equals ∑ᵢⱼ Aᵢⱼ dᵢⱼ/(nk) and derives the required contraction. The graph theorems are `graph_bound` for 0 ≤ ρ ≤ 1 and `graph_variance` for 0 ≤ ρ ≤ 1/3.
* [Ptolemy](Ptolemy.lean) proves `Walk.two_edges` directly from Ptolemy and reversibility. Adding the two-sided Rayleigh estimate gives `Walk.ptolemy_mixing`, namely ℓ² ≤ 2(m²+ρv). Neither uses a mass budget. Thus the first inequality used in §18 is available under the restricted normalization there.
* [Mass](Mass.lean) proves `expander_bound` from the two-sided Rayleigh estimate in [Mixing](Mixing.lean), using the two-edge and product estimates in [Ptolemy](Ptolemy.lean). For 0 ≤ ρ ≤ 1 the conclusion is ℓ/C ≤ √((1+ρ)/2) for any positive budget C.
* [Norm](Norm.lean) proves `finite_variance` for reversible walks under a single contraction hypothesis, 0 ≤ ρ ≤ 1/3 and C ≤ 1. This is Theorem 5, including the terms ρv²/3 and m(1−2m)². [Stability](Stability.lean) proves ℓ²+v²/9 ≤ 1/2 under the same assumptions. The separate `edge_concentration` estimate in Lemma 6 requires only the reversible edge law, Ptolemy, 0 ≤ d ≤ 1 and m ≤ 1/2. It allows either sign of 1/2−ℓ² and has no contraction assumption.
* [Sampling](Sampling.lean) proves the kernel estimate `sampling_bound` of §3, (λᵀdλ)² ≤ 2k/(k−1), from the squared-distance identity, a symmetric unit-diagonal matrix K and nonnegative entry sum on each list of k ≥ 2 sampled indices, with repetitions allowed. Positive semidefiniteness of small principal blocks is sufficient by hand. The empirical sampling identity in §10 and the support argument of §18 are hand proofs.
* [Projections](Projections.lean) and [Active](Active.lean) prove a Gram estimate and the root-improved active count from the specified innovation identities, pairwise bounds and parameter margins. [Localization](Localization.lean) proves the obstruction to too many witnesses near a degenerate face, the algebraic future-jump criterion and the identity for normalized speed. These statements take their local geometric inputs as hypotheses.
* [Transversal](Transversal.lean) proves the deterministic estimate in Corollary 20. For any law on D sites, a zero-diagonal table whose squared positive deviations (d²−1/4)₊² sum to at most 1/144 has mean squared distance at most 1/4−1/(6D). Conditioning the edges, selecting the matching, applying the nerve theorem and deriving the final constants are hand arguments.

Calculating the spectrum, constructing the CAT(0) space, the quadrangle criterion, Proposition 7, graph families, consistency of sign laws, topology, limits, weighted transfer, support hierarchy and tensor application remain outside Lean. The supplied sources contain no added axioms, proof holes or native decision oracles.
