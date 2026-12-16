# What the conclusions use

Sections 1–18 are independent of the tensor hypotheses. The examples disprove the geometric estimates proposed in Tomar §10.2. Zhou’s Problem 8.1 concerns actual spectral points and remains open here. The two arguments shared with the companion manuscript are reproduced in §§2 and 18.

## Geometric dimension

Section 1 uses the supremum of covering dimensions of compact subsets. Section 11 proves vanishing of integral homology in degrees at least d for open subsets, using a compact filling and the nerve of a fine cover. This works for incomplete targets. The nerve theorem for finite families of open balls then gives the homology and Helly statements used in §§10–16. In §16 the restricted partition of unity on the final overlap only needs the absence of a full intersection there.

## Proposition 27 is conditional

The three inputs are stated in [§19](paper/spectral.tex). The field restrictions below concern direct uses in this proof. No independence of arguments within the cited preprints is asserted.

| Range | Result used | Source |
| --- | --- | --- |
| All fields | Duality, wire evaluations and the copositive mass bound | [Zhou v3](https://arxiv.org/abs/2611.38525v3), Theorem 2.15 and Lemmas 2.29 and 3.2 |
| Prime fields, including ℚ | Normalization on subsets, zero-distance quotient, tree bound and a price-preserving complete geodesic CAT(0) extension | [Euclidean geometry](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf), §2.2, Corollary 3.4 and Theorem 4.3 |
| Same extensions | Joint convexity, including repeated legs, and submodularity on intersecting finite sets | Euclidean geometry, Corollary 3.4 and Proposition 5.2. See also Zhou, Lemma 3.7. |

In [Tomar’s notation](https://hexagonmath.org/pdf/2612.00226v5#page=8), the proof uses parts of H1, H5 and H6. Restriction preserves binary wires and diagonals. Extraction on six parties uses countably many evaluations, as in the proof of Lemma 7.1 of *Euclidean geometry*. Neither the spectral limit rule H2 nor scalar extension H3 is a separate input.

The argument adapts the first variation from the proof of [Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf), Theorem 4.2, and the segment argument from the proof of *Euclidean geometry*, Theorem 5.3. It needs neither mean-width formula, including the convex patch law H9. The inclusion of the ten-segment sum is finite. The proof of segment additivity takes a small-scale limit for fixed chain length before letting that length grow. The [exact check](checks/octahedron.py) verifies the inclusion and the length comparison. The factor 1.1093898 concerns the price of the limiting octahedron relative to its allowed scale. The separation in Proposition 27 is existential.

## Source versions

These SHA-256 digests identify the PDF copies used for the spectral comparison. The external PDFs are separate from the distribution. A later revision at the same URL may have different bytes.

| PDF | SHA-256 |
| --- | --- |
| Tomar, Hexagon 2612.00226v5 | `28466123b35fee0f958e0677d4917daadf9c021a6cac6f20015177514ac209dd` |
| Zhou, arXiv 2611.38525v3 | `dbc53915b333e4c2ba8bc45d7ba3105b0a2acdb0eb8974955b04b2f41cc8fe03` |
| Euclidean geometry, 24 November 2026 | `7800f8d812fefb03a080baf10662fa905cb932aaa3da94c8897eb8477fc385e5` |
| Arithmetic tensor geometry, dated 9 December 2026, released 11 December | `532b755b3da3966c6bcca40d8fc0ecbace19c87170c0ee0eb41456185f763a68` |

The [Lean guide](lean/README.md) and [replay transcript](evidence/lean.txt) give the executable dependencies and the scope of the formal checks. The tensor application is a mathematical argument outside Lean.
