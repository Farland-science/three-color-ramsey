# Simultaneous affine bounds for three-color Ramsey numbers

Nikita Lebedev · December 25, 2026 · Preprint

[Read the paper](paper/affine.pdf) · [LaTeX source](paper/affine.tex) · [Proof guide](lean/ProofGuide.md) · [Formal statements](lean/Challenge.lean) · [Proved statements](lean/Solution.lean)

Color every edge of a complete graph red, blue or green. How many vertices guarantee a group of size *k* with all its edges the same color? For all sufficiently large *k*, fewer than $18.75^k$ vertices suffice.

Theorem 1.1 covers unequal targets as well. For positive integers $a,b,c$ there is a common constant $C$, independent of the orders, such that

$$
\log R(a,b,c) \le 0.97706(a+b+c)+C.
$$

In particular the upper limit of the $k$-th roots of $R(k,k,k)$ is at most $\exp(2.93118)<18.75$. The logarithm is natural. The argument gives no explicit starting value of *k* and does not determine the optimal growth rate.

## How the proof works

In a coloring with no target clique, choosing a vertex lets us pass to one of its color neighborhoods and lower the corresponding target by one. This creates new questions with different target sizes. The proof controls many such questions together. It bounds the largest excess over a finite family of candidate inequalities. Each comparison forces that excess below a fixed fraction of itself plus a bounded error. This works even when the estimates refer to each other in a cycle. Figure 1 of the paper shows one such cycle.

## Verification

| Material | Scope |
|---|---|
| [Article certificate](check/witness.json) | 12,236 supports before permutations. The paper gives the graph comparison and limiting arguments. The programs check the finite inequalities. |
| [First calculation](check/verify.py) and [second calculation](recount/planes.py) | Two implementations share the same article data. The second also uses [polynomial interpolation](recount/curves.py). All acceptance tests use integers or rational enclosures. |
| [Lean 4 proof](lean/README.md) | The full main theorem, including attainment of the least order, one constant for all positive triples and the eventual diagonal bound. A separate certificate has 1,414 supports. No external numerical Ramsey bound is assumed. |
| [Example comparison](compare.py) | Evaluates the indicated directions using exact integer coefficients and checks the figure’s three arrows. It makes no inference about the validity of the numerical certificates on its own. |

The row numbers refer to different tables. In the following table, coefficients bound the logarithm divided by *k* up to a vanishing error. Nonintegral clique orders are rounded down. The exact decimals in the last column come from the five explicitly checked forms in Lean.

| Orders | Article row | Article coefficient | Lean row | Lean coefficient |
|---|---:|---:|---:|---:|
| $(k,k,k)$ | 0 | 2.93118 | 0 | 2.93118 |
| $(k,k/4,k/4)$ | 894 | 1.191702700315265 | 173 | 1.192231417185565 |
| $(k,k/2,k/2)$ | 1038 | 1.91660238732777 | 264 | 1.9142380804481 |
| $(k,k,k/4)$ | 12181 | 1.92875829075726 | 1369 | 1.92919075981682 |
| $(k,k,k/2)$ | 12233 | 2.39449398865072 | 1410 | 2.39465659938814 |

The strict upper coefficients 1.192 and 1.929 for the quarter-order examples in the introduction rely on the article calculation. Rounding the compact table to three decimals would conceal this distinction. The compact values imply the introduction’s other two strict inequalities, 1.917 and 2.395.

### Run the checks

From the repository root with Python 3.10 or newer, assertions enabled and no extra Python packages, run

~~~sh
python3 -B verify.py
~~~

This checks the file hashes, compares the Lean source with the recorded verification receipt and runs both exact arithmetic calculations and the example comparison. It does not run the Lean kernel. To check just the recorded file identities and receipt, use the following command.

~~~sh
python3 -B verify.py --receipts-only
~~~

For a fresh proof build with Lean 4.37.1, see the [Lean instructions](lean/README.md). The [standalone statement file](lean/Challenge.lean) gives the precise definition of the Ramsey number and the quantifiers in the three claims. The [proof](lean/Solution.lean) and statement can be compared with Lake Comparator. The [local verification record](lean/receipt.json) is specific to this revision.

The [original publication](https://github.com/Farland-science/three-color-ramsey/tree/14e2e58d7da575c55e327aeb27f26e245f74dd4c) contains the same paper and a Lean 4.24.0 development. This version ports that proof to the module system and adds an independently readable statement file. The [formalization metadata](lean/formalization.yaml) describe the sources, scope and review history. This snapshot is distributed under [CC BY 4.0](LICENSE).

To build the article locally with a LaTeX installation including TikZ and Latin Modern, run

~~~sh
cd paper
pdflatex -no-shell-escape -halt-on-error affine.tex
pdflatex -no-shell-escape -halt-on-error affine.tex
pdflatex -no-shell-escape -halt-on-error affine.tex
~~~

Build in a working copy. A different TeX distribution can change the output PDF hash. The verification commands above apply to the supplied files.

## Background and contributions

The introduction discusses earlier work on two-set methods, simultaneous neighborhoods, reuse of estimates and shifted comparisons. [Chen, Fan and Wang](https://arxiv.org/abs/2612.04894v2) use two supporting lines for a single profile in the two-color case. An [earlier multicolor draft](https://github.com/Luxfeier22331/multicolour-ramsey-bounds/blob/3936b6a6f07d9c6320df77d66242e74a0efd5470/refinement/Ramsey.pdf) takes a finite maximum over target lists. [Shanahan](https://hexagonmath.org/2612.06657v1) gives the underlying host comparison, a contraction for the excess of a single profile in Lemma 3.4, and a bound with exponent 2.9539 on the diagonal. [Du’s Lean source](https://github.com/math-optimization-problems/c17c-three-color-diagonal-ramsey/blob/1008961fca334ebe69451ecf88985f2e02704137/upper-bound-lean/Solution.lean) gives an eventual diagonal base of 19.15. The present argument closes a family of global linear estimates with separate weights on the original graph and on its columns. The [Lean notes](lean/README.md) and the paper give full source credits.

The numerical search allowed cyclic reuse of supports. The shift was developed in earlier drafts of this work. An independent AI-assisted check of one of those drafts produced the degree-nine polynomial. The optimizer is unnecessary for verification. The [arithmetic guide](lean/Arithmetic.md) explains how the proof checks the required inequalities.

## AI assistance

Generative AI tools assisted with proof exploration, verification code, and editing. The author is responsible for the paper’s entire content.
