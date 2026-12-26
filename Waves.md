# Unit-slope corner extraction

The finite calculation in `UnitRuns.lean` uses only Init. Run `lean -j1 -M 1500 UnitRuns.lean` using Lean 4.24.0. The [complete log](Lean-check.txt) lists the dependencies of each theorem.

## Interpretation

The namespace is `UnitRuns.Extract`. A `Surd` is an integer triple interpreted as $(a+b\sqrt{57})/c$. Addition and multiplication use the formulas of `UnitRuns.Surd`, followed by cancellation of a common positive factor. Division uses the conjugate and the norm. The zero denominator marks invalid arithmetic and propagates through addition, multiplication and reciprocal. No exact output in the certificate has a zero denominator.

A `Jet` consists of four coefficients in ascending order. Multiplication is the convolution truncated after degree three. The inverse coefficients solve the product equation successively starting with the reciprocal of the constant. The inputs $x=1+s,y=1,z=(1+s)^{-1}$ are the critical curve. The other large root starts at $(-11-\sqrt{57})/8$. The two Newton updates in `root` use the sum

$$
\ell=-\tfrac32(1+uv/6-r(u)-r(v))-u-v,
\qquad r(u)=\frac{3u+2u^2}{3(4+u)}.
$$

The theorem `roots_correct` checks both Vieta relations, the constant branches and the symbol-sum equation on the seven ordered input pairs used. The list `phi` contains six ordinary permutations and the two triples of reflected waves with one representative of each equal pair. The two reflected triples use respectively the restrictions $l<m$ and $m<n$ on the permutation indices. Every wave stores its amplitude $w$ and bases $X,Y$ in $wX^iY^j$. The two residual terms for each reflected wave come from its opposite wall. The coefficients are obtained from the split $2X/3-5X/(3(4+X))$. For the right reflection the lost direction has multiplier $Y/X$ and its rational base is $-Y/4$.

## Pairings

The function `divideGrid` solves the equation $H=(1-X(s)U(h))Q$ in ascending powers of $s$ through three, with each coefficient a jet in $h$. Thus `pair` extracts the coefficient of $s^3h^3$ in the product of amplitudes divided by both geometric denominators. The first-order tail sum changes the amplitude to $w/(1-X)$. Exchanging the two spatial coordinates swaps $X,Y$.

For economical kernel evaluation the intermediate waves and row sums are written as explicit witnesses. The three list equalities `pEQ`, `eEQ`, `bEQ` and the individual row equalities verify these witnesses by kernel reduction. No table is postulated. The end definitions `computedP`, `computedG` and `computedB2` depend only on the critical root, curve, wave and pairing formulas. The three final triples enter as comparison targets.

The Lean calculation concerns this finite algorithm on integer triples. The real comparison rule and the final inequalities are verified in `analysis/Projection.lean`. Identifying all the arithmetic with the analytic wave and residual and justifying the convergence of the geometric series require separate arguments.

## Checked conclusions

The statements `computedP_eq`, `computedG_eq`, and `computedB2_eq` give normalized triple equalities. Theorems `intervals` and `strict_margins` state the bounds directly on the computed values. The two additional checks `common_symbol` and `wall_cancellation` verify the equal bulk multiplier sums and the equality of the boundary residuals at the level of cubic jets. The latter collects the 48 raw terms and the negatives of the 12 reduced terms by matching both spatial bases, requiring zero total amplitude in every group.

The `decide +kernel` evaluations run in Lean's kernel. The local heartbeat settings give the finite arithmetic additional reduction time.
