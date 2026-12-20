import KS.Stability.FiniteIntervals.HLPhysicalLargeScaleLoss
import KS.Stability.FiniteIntervals.HLBirthTwenty
open Set
namespace KS.Stability
/-- Uniform real-coordinate payment for the shallow height deficit.
Only the parent endpoint's deficit and the physical receiver's distances
in time and space enter. The old amplitude and its fixed jet coefficient
are the sole constants in the payment. -/
theorem finite_HL_actual_shallow_budget {ρ h B σ Δ a b x x₀ : ℝ}
    (hr : 0<ρ) (hr₁ : ρ≤1) (hh : 0<h) (hB : 0≤B)
    (sp : 0≤σ) (s1 : σ≤1) (ab : a≤b) :
    let M := (ρ^3)⁻¹
    let K := B/ρ^4+B/ρ^6+M^2/2
    let D := (5+4*B)*(h*M^2*σ)
    Δ≤h*M^2*σ → b-a≤h*σ → |x-x₀|≤h*M*σ →
      Δ+2*K*(b-a)+2*M*|x-x₀|+(x-x₀)^2/(2*h)≤D ∧ ρ^3*(|x-x₀|/h)≤σ := by
  intro M K D shallow age dist
  have mp : 0<M := inv_pos.mpr (pow_pos hr 3)
  have ds : 0≤h*M*σ := by positivity
  have ms : M^2=(ρ^6)⁻¹ := by dsimp [M]; field_simp [hr.ne']
  have rho2 : ρ^2≤1 := by nlinarith only [mul_le_mul_of_nonneg_left hr₁ hr.le,hr₁]
  have sm : ρ^6≤ρ^4 := by nlinarith only [mul_le_mul_of_nonneg_left rho2 (pow_nonneg hr.le 4)]
  have kc : K≤(2*B+1/2)*M^2 := by
    have H := div_le_div_of_nonneg_left hB (pow_pos hr 6) sm
    have eq : B/ρ^6=B*M^2 := by rw [ms,div_eq_mul_inv]
    dsimp only [K]; rw [eq] at H ⊢; nlinarith only [H]
  have agecost := (mul_le_mul_of_nonneg_right kc (sub_nonneg.mpr ab)).trans
    (mul_le_mul_of_nonneg_left age (show 0≤(2*B+1/2)*M^2 by positivity))
  have distcost := mul_le_mul_of_nonneg_left dist mp.le
  have quad : (x-x₀)^2/(2*h)≤h*M^2*σ/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have sq := sq_le_sq' (abs_le.mp dist).1 (abs_le.mp dist).2
    have P := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s1 sp) (sq_nonneg (h*M))
    nlinarith only [sq,P]
  constructor
  · dsimp [D]; nlinarith only [shallow,agecost,distcost,quad,mul_nonneg (mul_nonneg hh.le (sq_nonneg M)) sp]
  · have eq : ρ^3*(|x-x₀|/h)=(ρ^3*|x-x₀|)/h := by ring
    rw [eq]; apply (div_le_iff₀ hh).mpr
    have m := mul_le_mul_of_nonneg_left dist (pow_nonneg hr.le 3)
    have one : ρ^3*M=1 := mul_inv_cancel₀ (pow_ne_zero _ hr.ne')
    nlinarith only [m,congrArg (fun z : ℝ => h*σ*z) one]
end KS.Stability