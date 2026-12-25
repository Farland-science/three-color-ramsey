# Arithmetic and coverage

The check starts with the data printed in the Lean files. The files are sufficient to reproduce every proof. The search that selected the data and the generators that formatted them are outside the proof.

## Exact scale and orientation

[AffineBook.lean](AffineBook.lean) contains 1,414 rows. Each coordinate is an integer divided by $10^{14}$. [AffineRaw.lean](AffineRaw.lean) decodes a reference $6i+r$ as row $i$ under the permutation of rank $r$ in lexicographic order, starting at zero. Every reference lies in range, including zero-weight entries.

Each column has at most three references with nonnegative weights in units of $10^{-28}$. Its positive total weight is $t_j$. The auxiliary weight has scale $10^{-14}$. Each positive row price has scale $10^{-42}$. These scales make the combination of weights with slopes exact. Across all 2,508 active controls there are 7,524 coordinate budget checks. The five empty-region rows need no such control.

## Single-column comparisons

[AffineLinear.lean](AffineLinear.lean) separates the empty regions from the active ones. For the five empty records, indices 1, 287, 558, 799 and 1,027, the three upper degree caps sum to less than one. The other 1,232 controls use a density threshold $p$, a pair of parameters $y,z$ and a weighted mixture. [AffineLinearProof.lean](AffineLinearProof.lean) turns these checks into the hypotheses of [AffineOffer.lean](AffineOffer.lean).

The eight row modules beginning with [AffineFirstRows0.lean](AffineFirstRows0.lean) group consecutive controls. [AffineFirstRun.lean](AffineFirstRun.lean) proves the Boolean test covers every position of a group. [AffineFirstData.lean](AffineFirstData.lean) joins the groups without an omitted index.

## Two-column comparisons

There are 176 rows, indexed from 1,238 through 1,413, and 1,241 closed intervals. The two active colors have the same slope. After sorting their densities, retain thresholds $u,v$ with $u+v=S$. [AffinePairChain.lean](AffinePairChain.lean) checks the start $S/2$, all 1,065 joins and the last endpoint. [AffinePairData.lean](AffinePairData.lean) joins the row ranges. [AffineFee.lean](AffineFee.lean) proves the price test at both endpoints. [AffineBands.lean](AffineBands.lean) uses convexity to obtain a valid comparison on each full interval, including its endpoints.

Each interval uses one of six polynomials from [TwinData.lean](TwinData.lean). [TwinProof.lean](TwinProof.lean) validates the full family. Its dyadic subdivisions contain 17,568 terminal boxes. Of these, 996 lie strictly outside the ordered triangle, and 16,572 use the polynomial comparisons. [TwinShape.lean](TwinShape.lean) recovers both orders by symmetry. [PageTwinPower.lean](PageTwinPower.lean) handles the tails using four sign patterns of amplitude 0.268. The price test reserves $4\cdot 2^8/10^{11}$ and the sum of the column weights is strictly less than eight.

## Three-column prices

[AffineTop.lean](AffineTop.lean) gives 35 triangles with 105 vertex occurrences and 29 distinct vertices. The cap is $h=0.3764161373>\exp(-0.97706)$. After sorting the degrees the containing triangle has vertices

$$
 (1/3,1/3,1/3),\quad (h,(1-h)/2,(1-h)/2),\quad (h,h,1-2h).
$$

[AffinePatches.lean](AffinePatches.lean) proves coverage by bisection and checks every vertex against the ordered region. The least density is at least $1-2h>0.24$. [PageShape.lean](PageShape.lean) proves that the entropy price is convex and nonincreasing on this domain for tilts from $-0.300$ to $1$. [AffinePrices.lean](AffinePrices.lean) checks all vertex prices against the constant coefficient $73667037281372667904/10^{20}$. [AffineConvex.lean](AffineConvex.lean) extends the strict inequality over each entire triangle.

## Degree-nine polynomial

[AffData.lean](AffData.lean) gives the polynomial and the three shifted slices. The shift adds $0.075$ to the first coordinate. Choose a least shifted coordinate $a$ and let $t$ be the average of the other two. The right side of the bivariate comparison is

$$
 e^{a+0.584t}+0.0000395e^{-0.300a}+0.0000005e^{-0.300a+1.57t}.
$$

[AffGeometry.lean](AffGeometry.lean) covers all positions of the least coordinate, including ties. The two remaining coordinates sum to $2t$. Splitting their allowable range gives three slice formulas in a parameter $e$ between zero and one. [AffBernstein.lean](AffBernstein.lean) checks each as an exact combination of ten bivariate coefficient polynomials with nonnegative Bernstein weights summing to one. [AffBernsteinPack.lean](AffBernsteinPack.lean) justifies the integer representation used to check the identities.

[AffFaces.lean](AffFaces.lean) instantiates all thirty bivariate obligations on $-512\le a\le t\le512$. Three coincide exactly with earlier ones. The other 27 proof trees contain 43,566 terminal boxes, of which 3,390 are strictly exterior and 40,176 require a price comparison. [AffVerify.lean](AffVerify.lean) checks the position of every box and the four children of every split. [AffSafety.lean](AffSafety.lean) proves coverage for the full closed triangle. In particular a square touching the diagonal cannot be dismissed as exterior.

For a square written in normalized local coordinates $u,v$ between $-1$ and $1$, [AffLower.lean](AffLower.lean) bounds each exponential below by a constant or an affine tangent. After subtracting the affine lower bound, the linear and bilinear terms are bounded together. The exact maximum of $bu+cv+zuv$ on the square is the larger of $|b+c|+z$ and $|b-c|-z$. The other terms use absolute coefficients or, for powers even in both coordinates, the positive parts of their coefficients. [AffCorner.lean](AffCorner.lean) proves the resulting bound and [AffBounds.lean](AffBounds.lean) transfers it to the original coordinates.

[AffineCubic.lean](AffineCubic.lean) assembles the three primary exponential tests and six common terms. On the cube of radius 500 the shifted comparison pays for the polynomial. Outside that cube, the bound $4M^9$ for $M$ the largest absolute coordinate is absorbed by the signed tests in [PageEnvelope.lean](PageEnvelope.lean). The total weight is strictly less than fourteen. Eight sign choices of amplitude $0.2$ use a reserve of $8\cdot2^{14}/10^{14}$.

## Rounding direction

[PageScaledExp.lean](PageScaledExp.lean) uses a signed input with denominator $10^{20}$ and returns a lower estimate with denominator $10^{60}$. [PageExp.lean](PageExp.lean) uses $10^{16}$ and $10^{40}$ respectively. Both start from the nonnegative part of $1+x/2^n$ rounded down, then round down after each of $n$ repeated squarings. Monotonicity on the nonnegative reals and $1+y\le e^y$ prove the lower bound. The two choices use 60 and 40 squarings respectively.

For upper estimates the code certifies a reciprocal comparison at the negated argument. Logarithm comparisons use the strict monotonicity of the exponential. [AffineGrid.lean](AffineGrid.lean), [AffineDiv.lean](AffineDiv.lean) and [PageGrid.lean](PageGrid.lean) connect the integer checks to the real inequalities, including the sign of each divisor. The numerical checks are proofs by kernel reduction. No floating-point computation is used as evidence in those proofs.
