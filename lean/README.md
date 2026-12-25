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

## Reproducing the verification

Use Python 3.10 or newer, Git, Lean 4.24.0 and prebuilt Mathlib at revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7 with its [pinned dependencies](lake-manifest.json). Run the command from this directory.

    python3 -B check.py --lean /absolute/path/to/lean --mathlib /absolute/path/to/mathlib --output local-receipt.json

The [checker](check.py) verifies the revisions, compiles each module in [dependency order](modules.json) into a new empty directory and runs a separate [replay through the Lean kernel](Replay.lean). It uses only local dependencies. A full verification can take several hours. The reference build uses one thread and divides the largest arithmetic checks into separate modules.

The replay imports only the listed external Mathlib dependencies. It inserts the independent statements before the proofs and replays every local declaration into the same evolving kernel environment. It rejects axioms, incomplete declarations, unsafe code and duplicate names. It checks exact theorem types against the separately defined propositions and inspects the axiom dependencies of all seven endpoints and key intermediate results. The trusted inputs include the Lean compiler and kernel, the pinned prebuilt dependencies and the host environment.

The reference verification covered 161 source modules and 24,455 declarations with zero skipped. The original modular build reused previously checked compilations with matching source, object and direct import digests, then replayed every local declaration. Its build labels include these reused objects. The supplied checker instead starts with an empty directory and recompiles every local source. The only reported axioms at the endpoints are propext, Classical.choice and Quot.sound. See [proof-output.txt](proof-output.txt), [receipt.json](receipt.json) and [SHA256SUMS](SHA256SUMS).

## Mathematical background

The weighted comparison builds on the two-set approach of [Gupta, Ndiaye, Norin and Wei](https://arxiv.org/abs/2407.19026v2), the retained-set argument of [Lu and Wang](https://arxiv.org/abs/2609.14525v1), weighted induction by [Kim and Liu](https://arxiv.org/abs/2612.22375v1) and simultaneous-neighborhood comparisons in the preprints submitted by Tanaka ([two colors](https://hexagonmath.org/abs/2612.02856v1), [three colors](https://hexagonmath.org/abs/2612.05690v1)). [Sukhatankar](https://github.com/wamlat/swarm-math/blob/f1ae579423838533405f9c3c84d616667760427a/diagonal-ramsey-2.9921/RamseyLean/Paper/ramsey-proof.tex) uses maximum excess over a target profile. Grenfell develops [price pooling](https://hexagonmath.org/abs/2612.04268v4) and [translations](https://hexagonmath.org/abs/2612.06226v1). [Shanahan](https://hexagonmath.org/abs/2612.06657v1) gives the comparison with unequal weights and signed tilts, a bounded excess at a fixed target and a reduction to bivariate inequalities.

The proof here closes one family of global linear forms under simultaneous induction. It uses a shifted comparison and a degree-nine polynomial in three variables. The shift was developed in earlier drafts of this work. An independent AI-assisted check of one of those drafts produced the degree-nine polynomial. The formal verification establishes the stated propositions. It does not assess priority.

## AI assistance

Generative AI tools assisted with proof exploration, verification code, and editing. The author is responsible for the paper’s entire content.
