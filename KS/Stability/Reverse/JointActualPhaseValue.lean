import KS.Stability.Reverse.JointTrueShockOvershoot
open Set Filter MeasureTheory
namespace KS.Stability

/-- A signed phase kernel fixes the missing vertical offset of the true
curvature discrepancy. Only its first absolute moment is paid in the central
region; exterior deviations are paid against the actual exterior mass. -/
theorem reverse_joint_actual_phase_value (f w : ℝ → ℝ)
    {H A S : ℝ} (_A0 : 0≤A) (S0 : 0≤S) (iw : Integrable w)
    (ip : Integrable (fun x => f x*w x)) (im : Integrable (fun x => |x| *|w x|))
    (ortho : (∫ x,f x*w x)=0) (den : 1≤|∫ x,w x|)
    (large : ∀ x,H< |x| → |f x-f 0|≤2*A)
    (small : ∀ x,|x|≤H → |f x-f 0|≤S*|x|) :
    |f 0| ≤ S*(∫ x,|x| *|w x|)+2*A*(∫ x in {x : ℝ | H< |x|},|w x|) := by
  let T := {x : ℝ | H < |x|}
  have mt : MeasurableSet T := measurableSet_lt measurable_const (continuous_abs : Continuous (fun x : ℝ => |x|)).measurable
  let g := fun x => (f 0-f x)*w x
  have ig : Integrable g := by
    simpa [g,sub_mul,Pi.sub_def] using (iw.const_mul (f 0)).sub ip
  have I : (∫ x,g x)=f 0*(∫ x,w x) := by
    simp only [g,sub_mul,integral_sub (iw.const_mul _) ip,integral_const_mul,ortho,sub_zero]
  have K := (iw.abs.indicator mt).const_mul (2*A)
  have L := im.const_mul S
  have bnd (x : ℝ) : |g x|≤S*(|x| *|w x|)+2*A*T.indicator (fun z => |w z|) x := by
    rw [show |g x|=|f x-f 0| *|w x| by simp only [g,abs_mul,abs_sub_comm (f 0)]]
    by_cases h : x∈T
    · rw [indicator_of_mem h]
      have h' := mul_le_mul_of_nonneg_right (large x h) (abs_nonneg (w x))
      nlinarith only [h',mul_nonneg S0 (mul_nonneg (abs_nonneg x) (abs_nonneg (w x)))]
    · rw [indicator_of_notMem h]
      have h' := mul_le_mul_of_nonneg_right (small x (le_of_not_gt h)) (abs_nonneg (w x))
      nlinarith only [h']
  have out := (abs_integral_le_integral_abs (f:=g)).trans (integral_mono ig.abs (L.add K) bnd)
  rw [I,abs_mul] at out
  change _≤∫ x,S*(|x| *|w x|)+2*A*(T.indicator (fun z => |w z|) x) at out
  rw [integral_add L K,integral_const_mul,integral_const_mul,integral_indicator mt] at out
  exact (by simpa using mul_le_mul_of_nonneg_left den (abs_nonneg (f 0)) : |f 0|≤|f 0| *|∫ x,w x|).trans out
end KS.Stability

