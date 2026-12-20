import KS.Stability.SeparatedScales.ReceiverWeightPrice
open Set MeasureTheory
namespace KS.Stability

/-- Combine the physical encounter clock and the additional bad times of the
actual shape fit on the very same restricted time measure. -/
theorem macro_flank_two_clocks {μ : Measure ℝ} [IsFiniteMeasure μ]
    {V B c T : ℝ} (vp : 0<V) (bp : 0≤B) (_tp : 0≤T) (geom shape : Set ℝ)
    (enc : (2048*(2*B))*V^(4*c+(3/10000000000+2/10000000000:ℝ))*μ.real geom≤T)
    (res : B*V^(4/3+4*c)*μ.real shape≤
      3*(V^(4/3-3/10000000000-2*(1/10000000000):ℝ)/512)/8*T) :
    B*V^(4/3+4*c)*μ.real (geom∪shape)≤
      (V^(4/3-3/10000000000-2*(1/10000000000):ℝ)/512)/2*T := by
  let η:=V^(4/3-3/10000000000-2*(1/10000000000):ℝ)/512
  let P:=B*V^(4/3+4*c)
  have hg:=separated_scale_receiver_weight_price vp enc
  have eg : P*μ.real geom≤η/8*T:=by
    convert hg using 1
    · dsimp only [P];rw [Real.rpow_add vp];ring
    · unfold η;norm_num
  have non : 0≤P:=by dsimp only [P];positivity
  have total:=mul_le_mul_of_nonneg_left (measureReal_union_le (μ:=μ) geom shape) non
  change P*μ.real shape≤3*η/8*T at res
  change P*μ.real (geom∪shape)≤η/2*T
  linarith only [total,eg,res]
end KS.Stability
