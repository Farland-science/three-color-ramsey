# Simultaneous affine bounds for three-color Ramsey numbers

This Lean project proves that there is an absolute constant $C$ such that for all positive integers $a,b,c$,

$$
 \log R(a,b,c) \le 0.97706(a+b+c)+C.
$$

Here $R(a,b,c)$ is the least order of a complete graph in which every coloring of the edges red, blue and green contains a red clique of size $a$, a blue clique of size $b$ or a green clique of size $c$. The logarithm is natural. For $R_3(k)=R(k,k,k)$ the proof gives

$$
 \limsup_{k\to\infty} R_3(k)^{1/k}
 \le \exp(2.93118)<18.749742144<18.75.
$$

In particular $R_3(k)<(75/4)^k$ for all sufficiently large $k$. The decimal constants stand for exact rationals. The proof gives no numerical starting value for $k$.

## Exact scope

[AffineStatement.lean](AffineStatement.lean) defines the propositions using only Mathlib. A coloring is a symmetric function on pairs of vertices with three possible values. Only distinct vertices enter the clique condition. The proof establishes attainment of the infimum defining the least winning order.

[AffineMain.lean](AffineMain.lean) proves seven statements in the namespace Page.Affine.

| Theorem | Proposition | Result |
|---|---|---|
| three_orders | TripleOrderClaim | Attainment for every triple, and one uniform logarithmic bound for all positive triples |
| affine_bound | AffineClaim | A uniform graph threshold for every triple of orders |
| five_planes | FivePlaneClaim | A common additive constant for five explicit linear forms and all their permutations |
| graph_rate | RateClaim | A uniform diagonal graph threshold |
| log_order | OrderClaim | The all-target logarithmic upper bound for the diagonal Ramsey number |
| ramsey | RamseyClaim | Attainment and both eventual strict power bounds |
| root | RootClaim | The limiting upper bound and strict real inequalities |

The [proof guide](ProofGuide.md) explains the comparison and simultaneous induction. The [arithmetic guide](Arithmetic.md) maps the checked inequalities to their exact data. The table in this proof has 1,414 rows. It gives the same main exponent as the longer certificate accompanying the paper. Its four asymmetric rows have different indices and numerical coefficients, listed in the proof guide. This project verifies the compact table only.

All witness data are included in the Lean source. The proof uses no external numerical oracle or previously proved quantitative Ramsey bound.

## Checking the statements

[Challenge.lean](Challenge.lean) gives the definitions and all three target statements using only Mathlib. The quantifier over the additive constant precedes the three target sizes. The graph is complete and undirected, the colors are labeled and a clique is a finite set of vertices. A zero target permits the empty set. The logarithmic estimate requires positive orders. The diagonal is the specialization with all three orders equal.

[Solution.lean](Solution.lean) proves those statements from [AffineMain.lean](AffineMain.lean). The identification of equal target sizes with the diagonal definition is [equal_orders](AffineOrders.lean). The same two definitions occur verbatim in both entry points. The three placeholders in the Challenge are intentional. The Solution has no import of the Challenge, and no placeholder is used in the proof. No definition is left for the solution to choose.

| Comparator target | Statement in the paper | Lean proof used |
|---|---|---|
| ThreeColourRamsey.uniform | Theorem 1.1 and existence of the least winning order | Page.Affine.three_orders |
| ThreeColourRamsey.eventual | Both eventual strict power bounds, including the abstract | Page.Affine.ramsey |
| ThreeColourRamsey.root | The upper limit of the k-th roots and the strict numerical inequalities | Page.Affine.root |

The stronger asymmetric examples with coefficients 1.192 and 1.929 use the larger article computation. None of the four asymmetric examples is a separate Comparator target. See the [comparison of the two tables](../README.md#verification).

## Reproducing the verification

Use a Linux host with Git, Python 3.10 or newer, bubblewrap with user namespaces, and the [pinned Lean toolchain](lean-toolchain). The [Lake manifest](lake-manifest.json) fixes Mathlib and all transitive dependencies. From the directory containing this README, run

~~~sh
python3 -B check.py
~~~

This downloads the required Mathlib cache, builds the proof with warnings treated as errors and builds the statement file separately. The three expected placeholder warnings come from the statement file alone. The [script](check.py) inspects the axioms of the seven original results and the three comparison targets. It invokes sandboxed Lake Comparator using the [public configuration](comparator.json) and a temporary copy that also runs the toolchain's NanoDa and con-ron kernels. It requires all three kernels, including Lean's, to accept the proof. The only permitted axioms are propext, Classical.choice and Quot.sound.

For a second check of every local proof module, including helper lemmas outside the three statements, run

~~~sh
python3 -B check.py --cached --replay-modules
~~~

This command assumes the dependencies are already available. It repeats Comparator, then uses Lean’s module checker to replay all 161 mathematical modules and the Solution module. The statement-only Challenge is excluded from that replay.

The [local record](receipt.json) summarizes the run and identifies its proof inputs. Its integrity can be checked with the [repository verifier](../verify.py). A local run cannot confer a registry identifier or independent authorship review.

## Project layout

The project directory is `lean`. It contains the comparison targets, [configuration](comparator.json) and [formalization metadata](formalization.yaml). The [CC BY 4.0 license](../LICENSE) applies to this snapshot. The [original Lean 4.24.0 proof](https://github.com/Farland-science/three-color-ramsey/tree/14e2e58d7da575c55e327aeb27f26e245f74dd4c/lean) and its original replay record remain at the article revision.

## Mathematical background

The weighted comparison builds on the two-set approach of [Gupta, Ndiaye, Norin and Wei](https://arxiv.org/abs/2407.19026v2), the retained-set argument of [Lu and Wang](https://arxiv.org/abs/2609.14525v1), weighted induction by [Kim and Liu](https://arxiv.org/abs/2612.22375v1) and simultaneous-neighborhood comparisons in the preprints submitted by Tanaka ([two colors](https://hexagonmath.org/abs/2612.02856v1), [three colors](https://hexagonmath.org/abs/2612.05690v1)). [Sukhatankar](https://github.com/wamlat/swarm-math/blob/f1ae579423838533405f9c3c84d616667760427a/diagonal-ramsey-2.9921/RamseyLean/Paper/ramsey-proof.tex) uses maximum excess over a target profile. Grenfell develops [price pooling](https://hexagonmath.org/abs/2612.04268v4) and [translations](https://hexagonmath.org/abs/2612.06226v1). [Shanahan](https://hexagonmath.org/abs/2612.06657v1) gives the comparison with unequal weights and signed tilts, a bounded excess at a fixed target and a reduction to bivariate inequalities.

The proof here closes one family of global linear forms under simultaneous induction. It uses a shifted comparison and a degree-nine polynomial in three variables. The shift was developed in earlier drafts of this work. An independent AI-assisted check of one of those drafts produced the degree-nine polynomial. The formal verification establishes the stated propositions. It does not assess priority.

## AI assistance

Generative AI tools assisted with proof exploration, verification code, and editing. The author is responsible for the paper’s entire content.
