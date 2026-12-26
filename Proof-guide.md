# How a logarithmic term survives integration

This is a reading guide to the statements in [Saddle.lean](analysis/Saddle.lean), [Projection.lean](analysis/Projection.lean) and [UnitRuns.lean](UnitRuns.lean). All asymptotic estimates below are one-sided at zero.

## Real moments

Take $p,m\in\mathbb N$ including zero, $t>0$, and set

$$
X=t^2+y^2,\qquad M_{p,m}(t)=\int_{-1}^1 X^p\log^m X\,dy.
$$

Write $R_N$ for the class of functions that agree with some even polynomial up to $O(t^{2N})$. The polynomial and bound may depend on $N$. A function in every $R_N$ is called regular below. No convergence of its asymptotic expansion is required. In Lean these classes are called `Reg`. A real analytic function of $t^2$ belongs to each class by successive division of the Taylor remainder by $t^2$ (`Reg.analytic`).

**One logarithm.** Elementary integration gives

$$
M_{0,1}=2\log(1+t^2)-4+4t\arctan(1/t).
$$

Using $\arctan(1/t)=\pi/2-\arctan(t)$ and expanding $1/(1+t^2)$ with a controlled integrated remainder gives $M_{0,1}=2\pi t$ modulo regular functions. The proof of `Reg.atan` integrates approximating even polynomials and applies the mean value theorem to the difference.

**An Euler equation.** For $m>0$ and $t>0$ differentiation under the integral is justified on the rectangle $[t/2,2t]\times[-1,1]$. Integrating the derivative in $y$ of $y\log^m X$ then gives

$$
(1-t\,d/dt)M_{0,m}=2\log^m(1+t^2)-2mM_{0,m-1}.
$$

The operator multiplies $t^{2k}$ by $1-2k$ and sends $tQ(\log t)$ to $-tQ'(\log t)$. If $(1-t\,d/dt)F$ is regular, then $F-at$ is regular for a single real $a$. To see this, invert the operator on an even approximating polynomial through error $O(t^{2N+2})$. Denote the inverse polynomial by $P$. The derivative of $(F-P)/t$ is $O(t^{2N})$. The mean value theorem bounds its variation between $s$ and $t$ by $Ct^{2N+1}$ for $0<s<t$ sufficiently small. Taking the supremum of the lower endpoints of these intervals gives a common limiting value $a_N$. The difference $t(a_N-a_0)$ belongs to $R_1$, forcing $a_N=a_0$ by comparing constant and linear terms. See `extend_rem`, `Reg.euler` and `euler_all`.

Induction now gives a single polynomial $Q_{0,m}$ for each $m>0$ with $M_{0,m}-tQ_{0,m}(\log t)$ regular. The step integrates $Q'_{0,m}=2mQ_{0,m-1}$ for $m\ge2$ and absorbs the linear term into the constant of integration. Its degree is $m-1$ and its leading coefficient is $m2^{m-1}2\pi$.

**Raising the power of X.** For $m>0$ integrate the derivative of $yX^{p+1}\log^m X$ to get

$$
\begin{aligned}
 (2p+3)M_{p+1,m}+2mM_{p+1,m-1}
 &=2(1+t^2)^{p+1}\log^m(1+t^2)\\
 &\quad+2(p+1)t^2M_{p,m}+2mt^2M_{p,m-1}.
\end{aligned}
$$

For $m=0$ the terms with factor $m$ drop out and the moments are regular. Induct on $p$, then on $m$. The singular term at log power $m>0$ is $t^{2p+1} Q_{p,m}(\log t)$ with degree $m-1$. Only the same-$m$ term on the right contributes to the highest log degree in the next row. Its leading coefficient is $m2^{m-1}L_p$ with

$$
L_0=2\pi,\qquad L_{p+1}=\frac{2p+2}{2p+3}L_p>0.
$$

This proves `all_logs` with $j=m-1$. The theorem `leading_limit` extracts the coefficient as a limit after subtracting an even polynomial.

## Collecting finite sums

Let $H(a,p,j)$ be real for all nonnegative $a,p,j$, and assume

$$
H(a,p,j)=0\quad\text{if }p<3(j+1),\qquad H(0,3(j+1),j)\ne0.
$$

Write $w=t^2$. The finite sum at $n$ is

$$
D_n(t)=\sum_{i=0}^n\sum_{a=0}^n H(a,n-a,i)t^{2a}M_{n-a,i+1}(t).
$$

Let $k(n)=\max(0,\lfloor n/3\rfloor-1)$. A representing array $S$ vanishes at $(n,i)$ for $i>k(n)$ and satisfies

$$
D_n(t)-t^{2n+1}\sum_{i=0}^{k(n)} S(n,i)(\log(t^2))^i\ \text{is regular for every }n.
$$

Such an array exists by the moment formula and finite addition. At $n=3(j+1)$ only $a=0,i=j$ can contribute to degree $j$. Conversion from $\log t$ to $\log w$ divides the leading coefficient by $2^j$. Every representing array has

$$
S(3(j+1),j)=H(0,3(j+1),j)(j+1)L_{3(j+1)}\ne0.
$$

Uniqueness at that degree matters because the definition permits a different regular approximation at every order. If $t^{2n+1}Q(\log t)$ belongs to $R_{n+1}$, the approximating even polynomial has zero constant term since $tQ(\log t)\to0$. Divide by $t^2$ and repeat until $t Q(\log t)$ lies in $R_1$. It follows that $Q(\log t)\to0$, so the coefficient at the stated degree is zero. Apply this to a difference of representations. See `strip_odd`, `Rep.unique` and `Represents.top_eq`.

## Why the formal Euler equation is impossible

In the sector $w^{n+1/2}$ the operator $2w\,d/dw$ acts on a log polynomial $P(x)$ by $(2n+1)P+2P'$. Consider a coefficientwise equation given by $\sum_{\ell\ge0}w^\ell B_\ell(2w\,d/dw)$ with integer polynomials and $B_0$ nonzero. Each output column uses only finitely many terms. At a new record log degree, earlier columns cannot contribute at that degree. We must have $B_0(2n+1)=0$. This can occur only finitely often. Lean proves the general finite initial bound in `UnitRuns.LogSeries.bounded_log_degree`.

The nonzero entries above are incompatible with that bound. This proves `QuadraticIntegral.integral_obstruction`. It is a result on a sequence of finite sums, with no assertion that a given generating function has this expansion.

## A sufficient condition from three scalar margins

The wave calculation gives triples $P,g,b$ interpreted as real numbers via $(a_1+a_2\sqrt{57})/a_3$. The theorem `real_margins` uses `comparison` on the certified triples to give $81b<2P^2$ and $9b<g$. See [Waves.md](Waves.md) for the finite computation.

Assume real $B,D,v,r$ satisfy $B^2=b$, $D^2\le9BD$, $2(P-v)^2\le D^2$ and $|g-r|\le BD$. From $(D-9B)^2\ge0$ one gets $BD\le9B^2$. Consequently $v=0$ would imply $2P^2\le81b$, and $r=0$ would imply $g\le9b$. Both are impossible.

Keep the vanishing hypothesis on $H$. Write $h_j=H(0,3(j+1),j)$. If $h_0=dcv^2$ and $h_{j+1}=-crh_j$ for fixed nonzero real $c,d$, every $h_j$ is nonzero. The preceding theorem now applies. This is `QuadraticIntegral.corner_obstruction`. It takes the energy inequalities and recursion as hypotheses.

The [operator proof](Operators.md) derives the energy bounds and recurrence under explicit assumptions on the infinite grid, the scalar data and the leading coefficient identities. See `UnitRuns.Inverse.rank_one_obstruction` for the resulting implication.
