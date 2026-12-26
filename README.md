# Quadratic projection and the unit odd-run budget

A Lean 4 library on the logarithms produced by quadratic projection and their incompatibility with polynomial recurrences. The motivating application is the boundary problem for exceptional runs in [Tong Niu, Question 16](https://arxiv.org/pdf/2610.03038#page=11). The unit budget permits at most $n$ odd maximal runs in the row word of a standard tableau of shape $(n,n,n)$.

**Scope.** This release proves component theorems. The assertion that the actual unit-budget tableau counts are non-P-recursive is **not** a theorem of this library. A proof would also have to establish a uniform singular expansion of the marked generating function, justify the projection of that expansion and connect an analytic differential equation to the formal coefficient equations. No claim of priority or peer review is made.

## From integrals to an obstruction

### An integral on a real interval

Put $t>0$ and let $p,j$ be arbitrary nonnegative integers. Define

$$
I_{p,j}(t)=\int_{-1}^1 (t^2+y^2)^p \log^{j+1}(t^2+y^2)\,dy.
$$

There is one polynomial $Q$ of degree $j$ such that for every requested accuracy $N$ there is an even polynomial $P_N$ with

$$
I_{p,j}(t)=P_N(t)+t^{2p+1}Q(\log t)+O(t^{2N+2}).
$$

The leading coefficient of $Q$ is $(j+1)2^j L_p$, where $L_0=2\pi$ and $(2p+3)L_{p+1}=(2p+2)L_p$. It is positive. Setting $w=t^2$ gives degree $j$ in $\log w$ at the half-integral power $w^{p+1/2}$, with coefficient $(j+1)L_p$. Thus exactly one logarithm is lost. The remainder estimate holds as $t$ decreases to zero.

In [analysis/Saddle.lean](analysis/Saddle.lean), see `QuadraticIntegral.all_logs`, `lead_pos` and `leading_limit`. The last theorem subtracts an even polynomial and gives the actual one-sided limit after division by $t^{2p+1}\log^j t$. The proof differentiates under the integral on positive intervals and solves an Euler equation on even polynomials with a controlled remainder. Integration by parts then raises $p$. The case of one logarithm also has an exact arctangent formula, `single_log`.

### The formal obstruction

An Euler equation with a nonzero initial polynomial bounds the logarithmic degrees of a formal solution in a fixed rational exponent class, provided each column has finite log degree. At sufficiently large exponents the initial polynomial never vanishes. A new record degree in a later column would force such a zero. See `UnitRuns.LogSeries.bounded_log_degree` in [UnitRuns.lean](UnitRuns.lean).

Now consider formal monomials $w^a X^p \log^m X$ with $X=w+y^2$. Suppose log degree $m>0$ first appears at $p=P(m)$ for a strictly increasing natural-valued function $P$, with nonzero coefficient at $a=0$ there. The projection rule `Beta` has zero constant term and nonvanishing first derivative with the recurrence above. Arbitrary higher zero-preserving maps are allowed. The projected half-integral sector cannot satisfy the formal equation. See `quadratic_obstruction`, `unbounded_obstruction` for irregular records under triangular changes, and `cubic_example` for an unconditional rational example with $P(m)=3m$.

### Combining the integral and the obstruction

[analysis/Projection.lean](analysis/Projection.lean) joins the two arguments directly. Let $H(a,p,j)$ be arbitrary real numbers vanishing for $p<3(j+1)$ and satisfying $H(0,3(j+1),j)\ne 0$. For each $n$, sum the integrals $H(a,p,j)t^{2a}I_{p,j}(t)$ over $a+p=n$ and $0\le j\le n$. All omitted higher log powers have coefficient zero by the support condition. In this finite sum, collect the terms of order $t^{2n+1}$ in powers of $\log(t^2)$.

The theorem `QuadraticIntegral.integral_obstruction` proves the existence of a representing coefficient array and rules out the formal Euler equation for **every** such array. At $n=3(j+1)$ the coefficient at log degree $j$ must equal $H(0,n,j)(j+1)L_n$. The uniqueness argument uses the different behavior of even and odd powers at zero. The theorem `example_obstruction` gives a concrete family without input hypotheses. See [the proof guide](Proof-guide.md).

The sums here are finite at each $n$. The theorem makes no interchange of an infinite series and an integral.

## Other checked results

* `UnitRuns.prec_euler` converts an eventual integer-polynomial recurrence into a nonzero homogeneous Euler operator. `UnitRuns.Chart.prec_pullback` provides a coefficient certificate for clearing denominators in $z=1/(24(1+w)^2)$. Its polynomial calculations use integer inputs and jets.
* `UnitRuns.Extract` checks a finite calculation on integer triples and truncated series. It verifies the root identities, bulk multipliers, wall cancellation, three corner values and strict margins from twelve waves and two sets of 144 pairings. See [the calculation guide](Waves.md). The theorems `QuadraticIntegral.comparison` and `real_margins` verify the inequalities over the reals. The theorem `corner_obstruction` shows how the scalar energy bounds and a specified recurrence imply the obstruction. Identifying the truncated calculations with the analytic reflection procedure and proving those energy bounds for the model remain separate steps.
* `UnitRuns.signed_diagonal`, `exact_odd_offset` and `cumulative_odd_offset` verify coefficient extraction and parity for signed offsets using the ballot-word model. Here $J$ counts odd maximal runs. Since $J\equiv 3n\equiv n\pmod 2$, the layer $J=n+2r+1$ is empty and its cumulative budget equals the preceding one.

## Reproduction

Both projects use Lean 4.24.0 (commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`). The root project uses only Init. Its kernel arithmetic is substantial. The finite certificates have local heartbeat allowances. A single worker suffices.

```sh
set -e
lean -j1 -M 1500 UnitRuns.lean > check.log
python3 -B audit.py check.log
cd analysis
lake exe cache get
lake build UnitRuns Saddle
lake env lean -j1 -M 2900 Saddle.lean > check.log
python3 -B audit.py check.log
lake env lean -j1 -M 2900 Projection.lean > projection.log
python3 -B audit.py projection.log Projection
```

The second project pins mathlib v4.24.0, commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, through [its manifest](analysis/lake-manifest.json). For a local cache one can also set `LEAN_PATH` to the matching package objects and run stock Lean directly, as in the release check. Each source ends with theorem inspections. Both `Lean-check.txt` files and `analysis/Projection-check.txt` preserve the actual reports. Each audit matches theorem names against the reports and permits only `propext`, `Classical.choice` and `Quot.sound`. The SHA-256 manifest covers the tracked files apart from itself.

## Context and provenance

[Vincent Zhu's work on constrained Young tableaux](https://arxiv.org/abs/2612.33707) motivates the reflection and logarithmic obstruction approach. The unit budget requires a varying number of allowed exceptions. The [earlier irrational-budget project](https://github.com/Fierthraix/irrational-run-budgets/tree/v1.0.0) uses a different criterion. The root file credits the earlier MIT sources used for the polynomial root bound and word enumeration.

AI-generated research and Lean proofs by OpenAI Codex for **@Fierthraix**. Released under the [MIT license](LICENSE).
