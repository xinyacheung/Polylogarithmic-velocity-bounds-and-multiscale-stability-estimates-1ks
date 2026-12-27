**[Polylogarithmic velocity bounds and multiscale stability estimates for the Kuramoto--Sivashinsky equation on the real line](https://arxiv.org/abs/2612.32945)**

Authors: Zihao Li, Qiao Ke, Zhongpu Qiu*, Xin-Ya Zhang*

This Lean 4 project formalizes global existence, uniqueness, higher regularity,
stability and velocity bounds for the one-dimensional Kuramoto–Sivashinsky equation. For a
real-valued initial height $\phi_0$ on $\mathbb R$, the equation is

$$
\partial_t\phi + \partial_x^2\phi + \partial_x^4\phi + (\partial_x\phi)^2 = 0,
\qquad \phi(0) = \phi_0.
$$

The [solution predicate](KS/HeightEquation.lean) requires the time-integrated
equation against every fixed spatial Schwartz test on each finite interval.
The solution is a continuous $H^1$ trajectory. Reality of the data is expressed
by invariance under complex conjugation in the underlying $L^2$ space.

## Main results

Start with [the overview](KS/Paper.lean). Each link below leads to the file
containing the proof. All seven declarations are in the namespace `KS`.

| Lean declaration | Mathematical statement |
| --- | --- |
| [`global_existence_uniqueness`](KS/GlobalExistenceUniqueness.lean) | For real $H^1$ data there is a unique global solution in the stated class. The $L^2$ norm of its slope grows by at most the factor $e^{t/4}$. |
| [`global_h3_regularity`](KS/H3Regularity.lean) | For $H^3$ data the same solution has compatible continuous $H^3$ lifts on all finite intervals, with an $H^2$ growth bound for its slope. |
| [`continuous_dependence_h3`](KS/H3ContinuousDependence.lean) | On each fixed interval the height solution map from real $H^3$ data to $C([0,T],H^3)$ is continuous. |
| [`global_h2_slope_stability_on_ball`](KS/H2SlopeStability.lean) | One pair of exponential stability constants works for every time horizon and every pair of initial slopes in a given $L^2$ ball. |
| [`global_h2_slope_stability`](KS/H2SlopeStability.lean) | The constants can be selected as functions of the sum of the two initial $L^2$ slope norms. |
| [`velocity_linf_log_bound`](KS/VelocityLinfBound.lean) | For every real initial velocity in an $L^2$ ball of radius $S$, the essential supremum at $t>2$ is at most $C_S(1+\log t)^{13}$. |
| [`velocity_linf_log_bound_unique_mild`](KS/VelocityLinfBound.lean) | The same bound holds for the unique continuous $L^2$ mild solution, with the prescribed initial trace and reality at every time. |

Writing $u = \partial_x\phi$ and $v = \partial_x\psi$, the two stability results
bound the difference of the **slopes** in the physical $H^2$ norm
$N_2(w) = \lVert(1-\partial_x^2)w\rVert_{L^2}$. For $t \geq 0$ they give

$$
N_2(u(t)-v(t)) \leq C(R)\,e^{\beta(R)t}\,N_2(u(0)-v(0)).
$$

The constants are independent of the time horizon. The estimate allows growth.

## Two velocity estimates

**Theorem B of the accompanying manuscript** starts with a real height
$V\in H^1(\mathbb R)$ and $\|V'\|_2\le R$. The original
[window estimate](KS/Stability/SeparatedScales/PolylogStrictPairReduction.lean)
`KS.Stability.polylog_actual_root_background` controls the continuous
representative of $2\partial_x\phi^V$ pointwise. At the right endpoint
of a window it gives $A_R(1+\log t)^{32}$ for $t>2$. This estimate is
still used in the slope stability proof.

**Theorem B.1** starts with any real $U_0\in L^2(\mathbb R)$, even when
it has no $L^2$ primitive. The [physical velocity](KS/MildSolutions/PhysicalVelocity.lean)
`physicalVelocity` is twice the original slope solution with initial datum
$U_0/2$. Its mild equation `IsPhysicalVelocityMildSolution` has quadratic
flux $U^2/2$ and corresponds to

$$
U_t=-\partial_x^2 U-\partial_x^4 U-\partial_x(U^2/2), \qquad U(0)=U_0.
$$

For each $S\ge 0$ one finite $C_S\ge 0$ works for every such datum with
$\|U_0\|_2\le S$ and every $t>2$. The bound is

$$
\|U(t)\|_{L^\infty(\mathbb R)}\le C_S(1+\log t)^{13}.
$$

Here `eLpNorm` at exponent `∞` uses Lebesgue measure. A sharper comparison
first gives a pointwise estimate for height data. Approximating $U_0/2$
by derivatives of real $H^1$ functions and passing to the limit in $L^2$
gives the essential supremum bound. For $U_0=2V'$ one can take $S=2R$.

## Build and verify

Install Git and [elan](https://lean-lang.org/install/). From the directory
containing `lakefile.lean`, run

```sh
lake exe cache get
lake build
lake env lean KS/Verify.lean
```

The [toolchain](lean-toolchain) pins Lean 4.35.0. The
[manifest](lake-manifest.json) pins Mathlib and its transitive dependencies.
The first command retrieves the official Mathlib cache. The initial build of
the local proofs can take several hours. To resume an interrupted build,
run `lake build` in the same checkout. For the existence and uniqueness proof
alone, use `lake build KS.GlobalExistenceUniqueness` after fetching the cache.
To build just the finite-energy result and its dependencies, use
`lake build KS.VelocityLinfBound`. The default `lake build` includes it
via `KS.Paper`. Build the full library before running the verification file.

[Verification](KS/Verify.lean) imports the three upstream Mathlib modules
alongside `KS` to catch declaration conflicts. It checks all seven full
signatures, the original exponent-32 window estimate, the factor of two in
the velocity and the factor of one half in its mild equation. It also derives
height existence and uniqueness with the tested integral equation written out.
The axiom check rejects dependencies outside `propext`, `Classical.choice`
and `Quot.sound` for the seven results, the expanded height theorem and
the velocity lemmas listed in the file. The final check inspects all 2,883
imported project modules, including their private declarations, and rejects
any project axiom. Its success line is
`PROJECT_AXIOM_CENSUS modules=2883 axioms=0`.

To use the library in a Lean file, write

```lean
import KS

#check KS.global_existence_uniqueness
#check KS.global_h3_regularity
#check KS.continuous_dependence_h3
#check KS.global_h2_slope_stability_on_ball
#check KS.global_h2_slope_stability
#check KS.velocity_linf_log_bound
#check KS.velocity_linf_log_bound_unique_mild
```

## Where to read the proofs

* [Foundations](KS/Foundations/) defines the Sobolev spaces, physical norms,
  test functions and time intervals.
* [Fourier](KS/Fourier/) and [Semigroup](KS/Semigroup/) develop the linear
  symbol, multipliers, evolution operators and smoothing estimates.
* [MildSolutions](KS/MildSolutions/) constructs the slope by contraction,
  proves uniqueness and recovers the height. [Energy](KS/Energy/) supplies
  the bounds needed for global continuation.
* [Regularity](KS/Regularity/) develops higher spatial regularity and the
  integral and differential formulations of the equation.
* [Stability](KS/Stability/) contains finite-interval comparisons and the
  auxiliary estimates for the all-time slope bound. The latter are grouped
  by topic and use the namespace `KS.Stability`.
* [Velocity bounds](KS/Stability/VelocityBounds/) contains the refined
  [height comparison](KS/Stability/VelocityBounds/HeightPath.lean),
  [local mass estimate](KS/Stability/VelocityBounds/HeightMass.lean),
  [primitive approximation](KS/Stability/VelocityBounds/PrimitiveApproximation.lean)
  and [passage to the limit](KS/Stability/VelocityBounds/AmplitudeTransfer.lean).
* [Mathlib](KS/Mathlib/) re-exports the upstream modules on second countability,
  Fourier convolution and Jensen's inequality for integrals. These three
  import paths use the pinned Mathlib definitions directly.

## Mathematical reference

Eitan Tadmor, [*The Well-Posedness of the Kuramoto–Sivashinsky
Equation*](https://doi.org/10.1137/0517063), SIAM Journal on Mathematical
Analysis **17** (1986), 884–893.

The global height existence and uniqueness, higher regularity and H² slope stability
results correspond to Theorems 2.4, 2.6 and 2.8 in that paper. The Lean
statements specify the solution class, the norms and the order of quantifiers
used in this formalization.
