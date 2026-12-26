# Three rational shifts on an infinite quadrant

The Lean source is [analysis/Operators.lean](analysis/Operators.lean). The main results are in `UnitRuns.Inverse`. The proof uses ordinary Hilbert space estimates. It treats both walls of the quadrant exactly.

| Result | Lean statement | Inputs |
| --- | --- | --- |
| Critical energy and uniqueness | [critical_walk](analysis/Operators.lean#L1605), [critical_injective](analysis/Operators.lean#L1911) | The energy estimate even works for contractions with an ordered cycle |
| Sector estimate and bounded inverse | [family_bound](analysis/Operators.lean#L1875) | Independent complex coordinates near zero in the stated sector, nonzero radial coordinate for the inverse |
| Uniform off-diagonal decay | [kernel_tail](analysis/Operators.lean#L2105), [family_decay](analysis/Operators.lean#L2166) | No sector condition for decay |
| Weighted inverse for a corrected walk | [cutoff_inverse](analysis/Operators.lean#L2199) | Lower bound and entry decay for one correction, small norm and smoothing for the other |
| Critical solution and two nonzero factors | [center_factors](analysis/Operators.lean#L2432) | Also a factorization, rapid right-hand side, convergence and scalar identifications |
| Obstruction from leading coefficient identities | [rank_one_obstruction](analysis/Operators.lean#L2286) | Solution, identified scalar data, rank-one identities, reflection symmetry and support |

## A direct proof of the energy bound

Let $V$ be a complex Hilbert space. Let $T,U,W$ be contractions with $WUT=I$. Write $\delta_T=I-T$ and $c_T(x)=\operatorname{Re}\langle\delta_T x,x\rangle$, and likewise for the other two. Put $C=c_T+c_U+c_W$ evaluated at $x$ and $\mathcal D(x)^2=2C$.

For any such $T$, expansion of the squared norm gives $\|\delta_T x\|^2\le 2c_T(x)$. The adjoint satisfies the same estimate with the same right side. Therefore a product of two differences has a pairing with $x$ bounded in modulus by the sum of the two costs. A product of three costs at most twice the sum of the outer costs, since the middle difference has norm at most two. The ordered identity gives

$$
\delta_T+\delta_U+\delta_W
=\delta_U\delta_T+\delta_W\delta_T+\delta_W\delta_U
-\delta_W\delta_U\delta_T.
$$

It follows that the absolute pairing of the left side with $x$ is at most $4C$. This is `cycle_bound`. The order of multiplication matters. Commutativity is unnecessary.

For $|a|\le1/2$, set

$$
R(T)=(I+aT)^{-1}(aT+bT^2),\qquad L=I-R(T)-R(U)-R(W).
$$

The inverse in this definition has a norm-convergent geometric series. The code uses this series for `run` and proves the cleared equation and uniqueness. With $u=(I+aT)^{-1}\delta_Tx$ one has

$$
R(T)x=B x-S\delta_T x+H\delta_Tu,\qquad
B=\frac{a+b}{1+a},\quad S=\frac{a+2b+ab}{(1+a)^2},\quad H=\frac{b-a^2}{(1+a)^2}.
$$

Multiplying by $I+aT$ verifies the identity. Since $(1-|a|)\|u\|\le\|\delta_Tx\|$, the last term paired with $x$ has modulus at most $2d\,c_T(x)$ whenever $d\ge0$ and $|H|\le d(1-|a|)$. Separate $2/5$ from the slope $S$ and use `cycle_bound` on the remaining slope. This proves `walk_lower`,

$$
\operatorname{Re}\langle Lx,x\rangle
\ge(1-3\operatorname{Re}B)\|x\|^2+
(2/5-2d-4|S-2/5|)C.
$$

At $(a,b)=(1/4,1/6)$ take $B=1/3$, $S=2/5$, $H=1/15$ and $d=4/45$. The coefficient of $C$ is $2/9$. Thus

$$
\boxed{\operatorname{Re}\langle L_*x,x\rangle\ge\mathcal D(x)^2/9.}
$$

### Walls and gap order

On $\ell^2(\mathbb N_0^2,\mathbb C)$ use zero values outside the quadrant and set

$$
(Tx)_{ij}=x_{i-1,j},\quad (Ux)_{ij}=x_{i+1,j-1},\quad (Wx)_{ij}=x_{i,j+1}.
$$

These are contractions and $WUT=I$ at **every** site. If $L_*x=0$, all costs vanish. In particular $x=Tx$. At $i=0$ the right side is zero, and induction gives $x=0$. This proves injectivity at the critical point. A bounded inverse there is not asserted.

In the usual gap order let $Jf(i,j)=f(j,i)$. Conjugating the three displayed shifts by $J$ gives the forward shifts by $(0,-1),(-1,1),(1,0)$, respectively. Their sum of rational functions is independent of this permutation. Accordingly `forward_energy` uses $x=Jh$ and $L_*x=Je$ for real grids $h,e$. The explicit real energy is the sum of the two squared backward differences, the squared diagonal difference $h(i+1,j)-h(i,j+1)$ and both axis sums of squares. The last two sums count edges that cross the walls. `Lattice.energy_identity` computes this energy and `Lattice.reflect_D` proves invariance under $J$.

### A sector of complex parameters

For complex $(\rho,\theta)$ near $(0,0)$ set

$$
a=\frac{(1-\rho)e^{2\mathrm i\theta/3}}{4\cos(2\theta/3)},\qquad
b=\frac{(1-\rho)e^{-2\mathrm i\theta/3}}{6\cos(2\theta/3)}.
$$

Here $1-2a-3b=\rho$. Work on the neighborhood with $|a-1/4|<1/12$, $|S-2/5|<1/60$, $|H|<1/12$, whose existence follows by continuity. Then $|a|<1/3$ permits $d=1/8$. For $|\arg\rho|\le\pi/3$ we have $\operatorname{Re}\rho\ge|\rho|/2$ and $|(1+a)^{-1}-4/5|\le 1/10$. Thus $\operatorname{Re}(1-3B)=\operatorname{Re}(\rho/(1+a))\ge 3|\rho|/10$. The preceding estimate gives

$$
\operatorname{Re}\langle Lx,x\rangle\ge
\frac{3}{10}|\rho|\|x\|^2+\frac1{24}\mathcal D(x)^2.
$$

For $\rho\ne0$ the inverse exists on the whole space and has norm at most $10/(3|\rho|)$. For surjectivity the proof restricts scalars to the reals, applies mathlib's Lax–Milgram theorem, then constructs the complex linear inverse. This step matters for a nonsymmetric walk. A lower bound on $\|Lx\|$ alone would give only injectivity and closed range.

The separate theorem [UnitRuns.Symbol.fourier_bound](analysis/Operators.lean#L1095) proves the scalar symbol bound with constant $7/60$ multiplying $|\rho|+\sum_j(1-\cos\xi_j)$ whenever the product of the three phases is one. The operator proof above avoids any need to transfer this scalar inequality through a Fourier transform.

## Decay and the corrected operator

Use the taxicab distance $d(x,y)$ between lattice sites. For $|a|\le1/2$, $|b|\le1$ and any integer $n\ge0$, `kernel_tail` proves

$$
|L_{xy}|\le 10\cdot 2^{-n}
\quad\text{if }n=0\text{ or }d(x,y)>2n+2.
$$

Here $L_{xy}$ is defined by evaluation on an actual unit coordinate vector. The cleared equation first gives $\|R(T)f\|\le 3\|f\|$. Each shift moves a site by distance at most two or yields zero. Beyond distance four from a unit source the terms $aTf+bT^2f$ vanish, leaving a single recursion with factor of modulus at most $1/2$. Induction proves the estimate for each of the three terms and then for their sum with the identity.

Choose the least $n$ such that $d(x,y)\le2n+4$. For $k\ge0$ define

$$
D_k=80\cdot2^k\sum_{l\ge0}l^k 2^{-l}.
$$

Comparison with its term at $l=n+3$ gives $|L_{xy}|(1+d(x,y))^k\le D_k$. This estimate works throughout a neighborhood of the two complex parameters.

Let $\|f\|_m$ denote the $\ell^2$ norm with weight $(1+i+j)^m$. In `Bound` a bound is required for each finite sum of squares. This avoids applying an unbounded multiplication operator to an arbitrary vector. `Rapid` means every such norm is finite. Return to the parameter neighborhood of the sector estimate with $|\arg\rho|\le\pi/3$ and let $L$ be the walk there. Suppose $A=ML+P$ and $\mathcal T=A+B'$ with $M\ge0$. The hypotheses of `cutoff_inverse` include

$$
\operatorname{Re}\langle Px,x\rangle\ge\tfrac34\|x\|^2-b_0\mathcal D(x)^2,\quad
b_0\le M/24,\quad
\|B'\|\le\tfrac14,\quad
\|B'f\|_m\le\beta_m\|f\|.
$$

Assume also $|P_{xy}|(1+d(x,y))^{m+5}\le d_m$ for all $m,x,y$, with $\beta_m,d_m\ge0$. At the center `center_controlled` allows $b_0\le M/9$ instead. Both $A$ and $\mathcal T$ have real part at least $I/2$.

For $w_R(i,j)=\min(R,1+i+j)$, the difference of $(m+1)$st powers is bounded by $(m+1)(1+d(x,y))^{m+1}(1+y_1+y_2)^m$. After multiplication by $|A_{xy}|$, the remaining decay $(1+d)^{-4}$ has row and column sums at most 16 by comparison with the product of two one-dimensional squared reciprocal bounds. The infinite matrix estimate `UnitRuns.Schur.operator_decay` gives

$$
\|[A,w_R^{m+1}]f\|\le K_m\|f\|_m,\qquad
K_m=16(m+1)(MD_{m+5}+d_m).
$$

Apply the unweighted estimate for $A$ to $w_R^{m+1}f$. Write $Af=\mathcal T f-B'f$, use $\|f\|\le 2\|\mathcal T f\|$, and induct. Taking $R$ large on any given finite set proves the full weighted result. A single inverse satisfies

$$
\|\mathcal T^{-1}g\|_m\le F_m\|g\|_m,\qquad
F_0=2,\quad F_{m+1}=2(1+2\beta_{m+1}+K_m F_m).
$$

The forward map also preserves rapid data, giving a bijection there. `residual_bound` applies the same estimate to differences. These results do not construct a particular cutoff $P$ or smoothing correction $B'$.

## What reaches the corner

For real grids use the bilinear pairing and $o=(0,0)$. Suppose $L_*Jh=Je$ with $h$ square summable. Define $u(i,j)=\sum_{a\ge0}e(i+a,j)$, assuming the displayed sums converge and $u$ is square summable. Summation by parts and the critical estimate give

$$
\mathcal D(h)^2\le 9\langle h,e\rangle\le9\|u\|\mathcal D(h),\qquad
2h(o)^2\le\mathcal D(h)^2,\qquad
|\langle Jh,e\rangle|\le\|u\|\mathcal D(h).
$$

Reflection preserves the energy. For a grid $P_0$ let $v=P_0-h$ and $r=\langle Jv,e\rangle$. Assume the three numbers $P_0(o),\langle JP_0,e\rangle,\|u\|^2$ agree with the [finite calculations](Waves.md) and the pairing converges as specified in Lean. The strict margins then give $v(o)\ne0$ and $r\ne0$.

The theorem `center_factors` obtains the solution itself if, in addition to the correction bounds, $Je$ is rapid and a map $F$ satisfies $L_* F f=\mathcal T f$ for rapid $f$. Indeed take $F(\mathcal T^{-1}Je)$. Uniqueness follows by injectivity. The operator commutes with taking real parts by uniqueness in each cleared equation, so the solution is real.

### From coefficient identities to a recurrence

The structure `TopData` specifies a test domain, maps $T_0,Q$, real coefficient maps $D_n$, and $\kappa\ne0$. It requires tests mapping to the source $e$ and to the unit vector $\delta_o$ under $T_0$, and a test where $Q$ is nonzero. The coefficient assumptions are

$$
D_0(T_0u)=\kappa v Q(u),\qquad
D_{n+1}(T_0u)=-\kappa D_n(e)Q(u),\qquad
D_0(T_0u)(o)=\langle J D_0(\delta_o),T_0u\rangle.
$$

The pairing in Lean is a total `tsum`. To apply the last identity as a statement about ordinary series one must justify convergence in the application. The identity is assumed for the indicated tests. These data are independent of the construction of the corrected inverse above.

Take $T_0z=\delta_o$. Symmetry yields $v(o)Q(u)=Q(z)\langle Jv,T_0u\rangle$. Since $v(o)\ne0$, the nonzero test forces $Q(z)\ne0$. Put $c=\kappa Q(z)/v(o)$. Substitution of the preimage of $e$ now gives

$$
D_0(\delta_o)(o)=c\,v(o)^2,\qquad
D_{n+1}(\delta_o)(o)=-c\,r D_n(\delta_o)(o).
$$

This is `TopData.scalar`. Under the additional hypotheses $H(a,p,j)=0$ for $p<3(j+1)$ and $H(0,3(j+1),j)=D_j(\delta_o)(o)$, `rank_one_obstruction` invokes the [integral theorem](Proof-guide.md). A representing array exists and every representing array fails the specified formal Euler equation.

## Why a logarithm costs at least three powers

The additional file [analysis/LogProduct.lean](analysis/LogProduct.lean) treats two independent formal variables $X$ and $Z$, where $Z$ records log degree. The argument works on any real vector space of inputs. Write

$$
R(X,Z)(T(X)+Z B(X))=K(X)+Z J(X).
$$

Here $R$ is a series of linear maps into real grids, $T,B$ act on the input space and $J,K$ take values in maps to grids. Assume $T_0$ is onto and $B_k=J_k=0$ for $k<3$. Only the coefficients of $Z^{j+1}$ for $j\ge0$ are needed, so `ProductLaw` asks for exactly those finite identities. The unspecified $K$ drops out. For each $n$ the identity is

$$
R_{n,j+1}T_0+
\sum_{k=1}^n R_{n-k,j+1}T_k+
\sum_{k=0}^n R_{n-k,j}B_k
=\mathbf{1}_{j=0}J_n.
$$

Induct on $n$ for all degrees simultaneously. If $n<3(j+1)$, all terms in the first sum vanish by induction. In the second sum $k<3$ is zero by hypothesis and $k\ge3$ leaves $n-k<3j$. The right side vanishes as well. Surjectivity now forces $R_{n,j+1}=0$. At equality only $k=3$ can remain in the second sum. This proves `ProductLaw.support` and `ProductLaw.edge`.

Assume the real test space embeds injectively and linearly into the grids and its image contains both $\delta_o$ and $e$. Suppose the cubic maps are $J_3u=\kappa P_0 Q(u)$ and $B_3u=\kappa e Q(u)$, interpreting the source in the embedded test space. Set $h=R_{0,0}e$. For the application at the center, the square summability of this grid and the equation $L_*Jh=Je$ are required separately. They do not follow from the equations of positive log degree. The two identities for $D_j=R_{3(j+1),j+1}$ in the preceding section follow immediately from the surviving terms. The first pairing symmetry, the nonzero test and the two nonvanishing factors then give an explicit formula for every leading entry. `CubicData.first_power` proves the least possible exponent is attained for each positive log degree. The one-dimensional example `sharp_example` realizes the formal quotient $X^3 Z/(1-X^3 Z)$ supported at the origin.

`product_obstruction` allows a parameter family of such products. Its collection assumption says $H(a,p,j)$ vanishes whenever all coefficients of power at most $p$ and log degree at least $j+1$ vanish throughout the family. Its other identification says the leading entries are multiplied by a fixed nonzero density. Under those assumptions it proves the Euler obstruction using the corner hypotheses above. Applying this formal calculation to analytic expansions still requires proving those identities and controlling the remainders.

## Remaining steps for Question 16

For the unit-budget tableau counts one still needs the analytic identification of the generating function, the actual reflected waves and cutoff estimates, the link to the finite jet computations, the uniform expansion and its coefficient identities, the projection with remainders, and the passage from an analytic differential equation to the formal equation. The conditional results describe what would suffice for those steps. No proof of non-P-recursiveness of these counts is claimed.

The reflection method and the idea of using the first term at each logarithmic degree come from [Vincent Zhu's paper](https://arxiv.org/abs/2612.33707) on two other restrictions. Its [Lean project](https://github.com/vzhu08/math-results/tree/main/results/young-runs/1a/AstraLive/YoungRuns1a) was consulted for context. This module uses mathlib, including `Mathlib.Analysis.InnerProductSpace.LaxMilgram`, and the earlier modules in this release. It imports no third-party research project.

AI-generated research, exposition and Lean proofs by OpenAI Codex for @Fierthraix. MIT.
