import KS.Stability.FiniteIntervals.HLJointContradiction
namespace KS.Stability
/-- Simultaneous accounting for the two normalized true cap inequalities,
with one measured dissipation G and independently signed boundary costs. -/
theorem finite_HL_joint_budget {D V M₄ G er cost pen c k cov ringE ringP : ℝ}
    (hD : 0<D) (hV : 0≤V) (hM : 0≤M₄) (hG : 0≤G)
    (mean : D≤D/4+V/2+|er|)
    (pressure : D*|er|≤(1/16)*G+c*D^2+k*(3*D^2+M₄)+ringP)
    (entropy : M₄/12+V^2/4+(1-5*(1/16 : ℝ))*G≤cov+cost*(D^2+M₄+V^2)+pen*V+ringE)
    (hcost : cost≤1/128) (hc : c≤1/512) (hk : k≤1/512)
    (hp : pen≤D/64) (hcov : cov≤D*V/64)
    (he : ringE≤D^2/128) (hr : ringP≤D^2/128) : False := by
  apply finite_HL_joint_contact_contradiction hD hM hG mean
  · have C := mul_le_mul_of_nonneg_right hc (sq_nonneg D)
    have K := mul_le_mul_of_nonneg_right hk (show 0≤3*D^2+M₄ by positivity)
    linarith only [pressure,C,K,hr,hG,hM]
  · have C := mul_le_mul_of_nonneg_right hcost (show 0≤D^2+M₄+V^2 by positivity)
    have P := mul_le_mul_of_nonneg_right hp hV
    linarith only [entropy,C,P,hcov,he,hG]
end KS.Stability
