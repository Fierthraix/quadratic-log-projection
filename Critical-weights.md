# Critical weights for every real slope

The results below concern the rational operator itself. The parameter $c$ is a real slope, the natural range being $0\le c\le3$ since a row word has length $3n$. This parameterization neither assumes nor proves that the counting sequence has the required singular expansion.

Set

$$
a=\frac{c}{3+c},\qquad b=\frac{3-c}{3(3+c)}.
$$

These weights satisfy $2a+3b=1$ and $(3-c)a=3cb$. On a complex Hilbert space choose **any** contractions $T,U,W$. Use the notation of the [operator proof](Operators.md), in particular $R(T)=(I+aT)^{-1}(aT+bT^2)$, $L_c=I-R(T)-R(U)-R(W)$ and $\mathcal D(x)^2=2\sum_T\operatorname{Re}\langle(I-T)x,x\rangle$. Then

$$
\operatorname{Re}\langle L_cx,x\rangle\ge m(c)\mathcal D(x)^2,\qquad
m(c)=
\begin{cases}
c/9,&0\le c\le3/2,\\
(18+3c-2c^2)/(3(3+2c)^2),&3/2<c\le3.
\end{cases}
$$

The constant is positive throughout $0<c\le3$. There is no cycle condition on the contractions in this real-parameter result. For the three quadrant shifts this gives injectivity, because zero energy forces the vector to equal its own shift with a zero first row. The bound at $c=0$ is zero and supplies no such conclusion.

See [three_real](analysis/LogProduct.lean#L477), [all_slopes](analysis/LogProduct.lean#L493) and [all_slopes_injective](analysis/LogProduct.lean#L533) in `UnitRuns.Product`.

## Why there are two branches

Fix one contraction $T$ and put $\delta=I-T$, $r=\operatorname{Re}\langle\delta x,x\rangle$, $u=(I+aT)^{-1}\delta x$, and $t=\operatorname{Re}\langle\delta u,x\rangle$. The crucial [two-sided estimate](analysis/LogProduct.lean#L336) is

$$
-\frac{2r}{1+a}\le t\le\frac{2r}{1-a}.
$$

For the upper bound, $(1-a)\|u\|\le\|\delta x\|$, and both $\|\delta x\|$ and $\|\delta^*x\|$ are at most $\sqrt{2r}$. For the other direction put $y=(I+aT)^{-1}x$. Then $u=\delta y$ by the cleared equations and $x=(1+a)y-au$. Thus

$$
2\operatorname{Re}\langle u,x\rangle\ge(1-a)\|u\|^2,\qquad
r=(1+a)\operatorname{Re}\langle u,x\rangle-a t.
$$

The adjoint estimate and the square of $(1+a)\|u\|-\|\delta^*x\|$ give

$$
-2(1+a)t\le(1+a)^2\|u\|^2+2r.
$$

Multiply the last inequality by $1-a$ and substitute the preceding two relations. The norm term drops out and $-2(1+a)t\le4r$ follows.

In the rational decomposition from [Operators.md](Operators.md) the constant, slope and quadratic coefficient become

$$
B=1/3,\qquad S=\frac{2}{3+2c},\qquad H=\frac{3-2c}{3(3+2c)}.
$$

The contribution of this direction to the energy is $Sr-Ht$. For $H\ge0$ use the upper bound on $t$. For $H<0$ use the lower bound. In each case the result is at least $2m(c)r$. Summing proves the stated inequality.

At $c=1$ this recovers $1/9$. At $c=3/2$ the quadratic coefficient vanishes, $R(T)=T/3$, and the quadrant energy is **exactly** $\mathcal D(x)^2/6$ by [midpoint_energy](analysis/LogProduct.lean#L518). At $c=2$, [slope_two](analysis/LogProduct.lean#L505) gives $16/147$. At $c=3$ the lower bound is $1/27$.

## A second finite corner calculation

[SlopeTwo.lean](SlopeTwo.lean) uses only Lean's Init library. It carries out the [cubic jet and pairing procedure](Waves.md) with different weights, roots and field arithmetic. In this calculation

$$
R(z)=\frac{6z+z^2}{3(5+2z)}
=\frac z6+\frac{7z}{6(5+2z)}.
$$

The geometric ratios are $0$ and $-2/5$. The pair sum for the other roots is $-6(1+uv/15-R(u)-R(v))-u-v$. At $u=v=1$ it is $-22/5$, with product one. The two roots are $(-11\pm4\sqrt6)/5$. The outer root here lies **below** the pole $-5/2$. It is distinct from the pole. No analytic continuation through the pole is inferred.

`UnitRuns.Two.Extract.roots_correct`, `common_symbol` and `wall_cancellation` check the cubic identities. The entries in the finite tables are intermediate values whose equalities to the wave formulas are proved before use. The final inequalities `intervals` and `strict_margins` concern the computed quantities themselves. For $C=147/16$ they give

$$
1.40<P_0<1.41,\qquad
0.00301<g<0.00302,\qquad
0.000055<B^2<0.000056,
$$

$$
C^2B^2<2P_0^2,\qquad C B^2<g.
$$

The field is encoded by integer triples $(a,b,d)$ representing $(a+b\sqrt6)/d$ with positive denominator in the comparison tests. These finite inequalities are checked by reduction in the kernel. See the [axiom report](SlopeTwo-check.txt). The certificate does not identify the formal jets with an analytic construction, transfer its field comparisons to real grids in Lean, or derive an obstruction for the actual slope-two counts. The real-grid obstruction in [Operators.lean](analysis/Operators.lean) still uses the slope-one certificate.

AI-generated research and proofs by OpenAI Codex for @Fierthraix. MIT.
