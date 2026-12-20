import KS.Stability.Reverse.JointFullFreeTraces
import KS.Stability.Reverse.JointExponentialTailMoments
import Mathlib.Analysis.Calculus.FDeriv.Measurable
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace KS.Stability

/-- Only the two decaying lower-order static coefficients contribute on the affine
rays. Their price is exponentially small for the same homogeneous test norm. -/
theorem reverse_joint_affine_static_tail_price {κ C : ℝ} (hk : 0<κ) (cp : 0≤C) :
    ∃ B : ℝ,0≤B ∧ ∀ (F b v : ℝ → ℝ) (H : ℝ),
      (∀ l u,AbsolutelyContinuousOnInterval F l u) →
      (∀ l u,AbsolutelyContinuousOnInterval (deriv F) l u) →
      Integrable (fun x => (deriv (deriv F) x)^2) → Continuous F → Measurable b → Measurable v →
      (∀ x,H≤|x| → |b x|≤C*Real.exp (-κ*|x|) ∧ |v x|≤C*Real.exp (-κ*|x|)) →
      let T := {x : ℝ | H≤|x|}
      let S := fun x => b x*(deriv F x)^2+v x*(F x)^2
      let N := (F 0)^2+(deriv F 0)^2+(∫ x,(deriv (deriv F) x)^2)
      IntegrableOn S T ∧ |∫ x in T,S x|≤B*Real.exp (-(κ/2)*H)*N := by
  obtain ⟨B₀,b₀,P₀⟩ := reverse_joint_exponential_tail_moments hk 0
  obtain ⟨B₃,b₃,P₃⟩ := reverse_joint_exponential_tail_moments hk 3
  refine ⟨8*C*(B₀+B₃),by positivity,?_⟩
  intro F b v H ac ad iq cf mb mv cap T S N
  let e := fun x : ℝ => Real.exp (-κ*|x|)
  let f := fun x : ℝ => e x+|x|^3*e x
  have E₀ := P₀ H
  simp only [pow_zero,one_mul] at E₀
  have E₃ := P₃ H
  have If : Integrable f := E₀.1.add E₃.1
  have cp₀ : 0≤N := by dsimp only [N]; positivity
  have hN := reverse_joint_full_free_traces F ac ad iq
  have pos (x : ℝ) := (Real.exp_pos (-κ*|x|)).le
  have pt (x : ℝ) (hx : x∈T) : |S x|≤(8*C*N)*f x := by
    obtain ⟨bb,vv⟩ := cap x hx
    dsimp only [S,f,e]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (deriv F x)),abs_of_nonneg (sq_nonneg (F x))]
    have h := hN x
    change (F x)^2+(deriv F x)^2≤8*(1+|x|^3)*N at h
    linarith only [mul_le_mul_of_nonneg_right bb (sq_nonneg (deriv F x)),mul_le_mul_of_nonneg_right vv (sq_nonneg (F x)),mul_le_mul_of_nonneg_left h (mul_nonneg cp (pos x))]
  have m : Measurable S := (mb.mul ((measurable_deriv _).pow_const 2)).add (mv.mul (cf.measurable.pow_const 2))
  have mt : MeasurableSet T := measurableSet_le measurable_const continuous_abs.measurable
  have upper := If.integrableOn (s:=T) |>.const_mul (8*C*N)
  have is : IntegrableOn S T := upper.mono' m.aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem mt] with x hx; simpa only [Real.norm_eq_abs] using pt x hx)
  have L := setIntegral_mono_on is upper mt (fun x hx => (le_abs_self _).trans (pt x hx))
  have R := setIntegral_mono_on is.neg upper mt (fun x hx => (neg_le_abs _).trans (pt x hx))
  change (∫ x in T,-S x)≤_ at R
  rw [integral_neg] at R
  have I := abs_le.mpr ⟨neg_le.mp R,L⟩
  change _≤∫ x in T,(8*C*N)*f x at I
  rw [integral_const_mul,show (∫ x in T,f x)=(∫ x in T,e x)+(∫ x in T,|x|^3*e x) from integral_add E₀.1.integrableOn E₃.1.integrableOn] at I
  have sum := add_le_add E₀.2 E₃.2
  change (∫ x in T,e x)+(∫ x in T,|x|^3*e x)≤_ at sum
  exact ⟨is,by linarith only [I,mul_le_mul_of_nonneg_left sum (show 0≤8*C*N by positivity)]⟩
end KS.Stability
