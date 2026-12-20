import KS.Stability.Reverse.JointIMSSquares
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Q2 localization error for the full small-age plus ancestor gauge.
Its only additional ancestor term is proportional to p₂ Θ Δ. -/
theorem reverse_joint_ims_error {ι : Type*} (I : Finset ι) (c d h : ι → ℝ)
    (norm : ∑ i∈I,(c i)^2=1) (first : ∑ i∈I,c i*d i=0)
    (second : ∑ i∈I,c i*h i= -(∑ i∈I,(d i)^2))
    (a A H q Y D Z Θ Δ : ℝ) (slope : A^2≤Θ*Δ) :
    let C := a+A
    let p₂ := ∑ i∈I,(d i)^2
    let p₄ := ∑ i∈I,(h i)^2
    |(∑ i∈I,jointSpatialDensity C H q (c i*Y) (c i*D+d i*Y)
      (c i*Z+2*d i*D+h i*Y))-jointSpatialDensity C H q Y D Z|≤
      8*p₂*D^2+2*p₄*Y^2+2*p₂*|Z*Y|+(1+12*a^2)*p₂*Y^2+12*p₂*Θ*Δ*Y^2 := by
  intro C p₂ p₄
  have ims := reverse_joint_ims_squares I c d h norm first second C H q Y D Z
  let U := ∑ i∈I,(2*d i*D+h i*Y)^2
  have u₀ : 0≤U := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have p₀ : 0≤p₂ := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have R : U≤p₂*(8*D^2)+p₄*(2*Y^2) := by
    dsimp only [U,p₂,p₄]
    rw [Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [sq_nonneg (2*d i*D-h i*Y)]
  have Cb : C^2≤2*a^2+2*(Θ*Δ) := by dsimp only [C];nlinarith only [sq_nonneg (a-A),slope]
  have Cg := mul_le_mul_of_nonneg_right Cb (mul_nonneg p₀ (sq_nonneg Y))
  have pos := mul_nonneg (sq_nonneg C) (mul_nonneg p₀ (sq_nonneg Y))
  have ab := mul_le_mul_of_nonneg_left (le_abs_self (Z*Y)) p₀
  have ba := mul_le_mul_of_nonneg_left (neg_abs_le (Z*Y)) p₀
  have base := mul_nonneg p₀ (sq_nonneg Y)
  rw [ims]
  change |jointSpatialDensity C H q Y D Z-U+2*p₂*(Z+C^2*Y)*Y+4*C^2*p₂*Y^2+p₂*Y^2-
    jointSpatialDensity C H q Y D Z|≤_
  apply abs_le.mpr
  constructor <;> nlinarith only [R,u₀,Cg,pos,base,ab,ba]
end KS.Stability
