import KS.Stability.FiniteIntervals.HLAverageDefect
namespace KS.Stability
/-- Fix one dissipation allowance for the two estimates at the same Gibbs
contact. Covers zero variance as well as a nonzero averaged pressure. -/
theorem finite_HL_joint_contact_contradiction {D V M₄ G er : ℝ} (pos : 0<D)
    (mom : 0≤M₄) (graph : 0≤G)
    (mean : D≤D/4+V/2+|er|)
    (pressure : D*|er|≤G/8+(D^2+M₄)/128+D^2/128)
    (entropy : M₄/12+V^2/4+G/2≤D*V/32+(D^2+M₄+V^2)/128+D^2/128) : False := by
  have H := mul_le_mul_of_nonneg_left mean pos.le
  have S : 0<D^2 := sq_pos_of_pos pos
  nlinarith only [H,pressure,entropy,mom,graph,sq_nonneg (D-V),sq_nonneg V,S]
end KS.Stability
