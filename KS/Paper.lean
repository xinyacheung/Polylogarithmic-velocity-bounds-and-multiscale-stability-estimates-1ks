import KS.GlobalExistenceUniqueness
import KS.H3Regularity
import KS.H3ContinuousDependence
import KS.H2SlopeStability
import KS.VelocityLinfBound

/-!
# The Kuramoto–Sivashinsky equation on the real line

For a real initial height φ₀ the equation is
  ∂ₜφ + ∂ₓ²φ + ∂ₓ⁴φ + (∂ₓφ)² = 0,  φ(0) = φ₀.

Use `import KS`. The main results below are in the namespace `KS`.

## Global solutions

* `global_existence_uniqueness` constructs a unique continuous H¹ trajectory
  on [0, ∞) for real H¹ data. On every finite interval it satisfies
  `IsHeightSchwartzIntegralSolution`, the time-integrated equation tested
  against each fixed spatial Schwartz function. The L² norm of the slope
  grows by at most the factor exp(t/4).
* `global_h3_regularity` lifts this same solution to compatible continuous
  H³ trajectories on closed time intervals for H³ data. It bounds the H²
  norm of the slope using an upper bound on the initial L² slope norm.
  `global_h3_regularity_at_initial_norm` uses that norm itself.

## Dependence on the initial data

* `continuous_dependence_h3` proves continuity of the height solution map
  from real H³ data into C([0, T], H³) for each finite T.
* `global_h2_slope_stability_on_ball` bounds the H² distance between two
  slopes by an exponential in time times their initial H² distance. The
  constants are uniform over all horizons and all pairs in an initial L²
  slope ball. The norm is `h2N2 u` = ‖(1 − ∂ₓ²)u‖₂.
* `global_h2_slope_stability` uses the sum of the two initial L² slope
  norms to select the constants, before the time interval is chosen.

## Physical velocity

The velocity is twice the slope when the initial height exists. For
arbitrary real L² data U₀, `physicalVelocity` doubles the slope solution
with initial datum U₀/2. Its quadratic flux is U²/2.

* `velocity_linf_log_bound` gives ‖U(t)‖∞ ≤ C(S) (1 + log t)¹³ for
  t > 2, uniformly for ‖U₀‖₂ ≤ S. The norm is the essential supremum.
* `velocity_linf_log_bound_unique_mild` also proves the mild equation,
  the initial trace, reality and uniqueness among continuous L² trajectories.

These are the finite-energy estimates of Theorem B.1 in the accompanying
manuscript. Theorem B uses the pointwise exponent 32 for H¹ height data.
Its window estimate `Stability.polylog_actual_root_background` remains
part of the original slope stability proof.

## Mathematical source

E. Tadmor, *The Well-Posedness of the Kuramoto–Sivashinsky Equation*,
SIAM Journal on Mathematical Analysis 17 (1986), 884–893.
https://doi.org/10.1137/0517063

The height existence, regularity and H² slope stability results correspond
to Theorems 2.4, 2.6 and 2.8 of that paper. See `KS.Verify` for the exact
statements.
-/
