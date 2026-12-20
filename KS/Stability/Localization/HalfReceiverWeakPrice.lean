import KS.Stability.Localization.HalfReceiverTestJets
open Set MeasureTheory Filter
namespace KS.Stability
/-- Each physical first derivative contributes a factor one half, and
the spacetime change of variables contributes four. Both weak fluxes
therefore return to the physical receiver with the same positive factor. -/
theorem local_half_receiver_weak_price (a b : ℝ) (ab : a≤b) (w X T : ℝ×ℝ→ℝ) (i : ℕ) :
    let G := fun z : ℝ×ℝ => X z*(w z)^(i+1)/(i+1)+T z*(w z)^i/i
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-(1/2):ℝ) (1/2)))
    let f := fun t x : ℝ => ((1/2:ℝ)*t,(1/2:ℝ)*x)
    Integrable G μ →
    (∫ t in 2*a..2*b,∫ x in (-1:ℝ)..1,
      ((1/2:ℝ)*X (f t x))*(w (f t x))^(i+1)/(i+1)+((1/2:ℝ)*T (f t x))*(w (f t x))^i/i)
      =2*∫ z,G z ∂μ := by
  intro G μ f gi
  let σ := (volume.restrict (Ioc (2*a) (2*b))).prod (volume.restrict (Ioc (-1:ℝ) 1))
  have tr := local_half_receiver_transfer a b (-(1/2)) (1/2) G gi
  norm_num only [show 2*(-(1/2):ℝ)= -1 by norm_num,show 2*(1/2:ℝ)=1 by norm_num] at tr
  let g := fun z : ℝ×ℝ => G (f z.1 z.2)
  have ig : Integrable g σ := tr.1
  have eq : (∫ z,g z ∂σ)=4*(∫ z,G z ∂μ) := tr.2
  calc
    _ = ∫ t in 2*a..2*b,∫ x in (-1:ℝ)..1,(1/2:ℝ)*g (t,x) := by
      congr 1; funext t; congr 1; funext x; dsimp only [g,G]; ring
    _ = ∫ z,(1/2:ℝ)*g z ∂σ := by
      rw [integral_prod _ (ig.const_mul _)]
      simp only [intervalIntegral.integral_of_le (show 2*a≤2*b by linarith),
        intervalIntegral.integral_of_le (show (-1:ℝ)≤1 by norm_num)]
    _ = _ := by rw [integral_const_mul,eq]; ring
end KS.Stability