import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
open Set
namespace KS.Stability

/-- The square-root front has enough velocity to absorb the local height
error at every positive elapsed time without integrating a logarithm. -/
theorem reverse_joint_local_sqrt_barrier {h r t : ℝ} (hp : 0<h)
    (rp : 0≤r) (tp : 0<t) :
    let B := fun z : ℝ => (h+8*z)*(r*Real.sqrt z)
    HasDerivAt B (8*(r*Real.sqrt t)+(h+8*t)*(r/(2*Real.sqrt t))) t ∧
    B t/(h+t)+(5/2:ℝ)*(r*Real.sqrt t) ≤
      8*(r*Real.sqrt t)+(h+8*t)*(r/(2*Real.sqrt t)) := by
  intro B
  have sp := Real.sqrt_pos.mpr tp
  have sq := Real.sq_sqrt tp.le
  constructor
  · have H := (((hasDerivAt_id t).const_mul 8).const_add h).mul
      ((Real.hasDerivAt_sqrt tp.ne').const_mul r)
    convert H using 1
    · funext z; dsimp only [B,Pi.mul_apply,id]
    · dsimp only [id]; ring
  · have cap : B t/(h+t)≤8*(r*Real.sqrt t) := by
      apply (div_le_iff₀ (add_pos hp tp)).2
      dsimp only [B]
      nlinarith only [mul_nonneg hp.le (mul_nonneg rp sp.le)]
    have low : 4*(r*Real.sqrt t)≤(h+8*t)*(r/(2*Real.sqrt t)) := by
      apply (mul_le_mul_iff_left₀ (mul_pos (by norm_num : (0:ℝ)<2) sp)).mp
      rw [mul_assoc (h+8*t),div_mul_cancel₀ _ (by positivity : 2*Real.sqrt t ≠ 0)]
      nlinarith only [mul_nonneg hp.le rp,congrArg (fun z : ℝ => r*z) sq]
    linarith only [cap,low,mul_nonneg rp sp.le]

end KS.Stability


