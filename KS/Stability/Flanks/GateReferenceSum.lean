import KS.Stability.Flanks.VarianceSum
open Set Filter MeasureTheory
namespace KS.Stability

/-- Both the unresolved core strip and the measured wing variances
pay the transition comparison on the same counted family. -/
theorem macro_flank_gate_reference_sum {ι : Type*} (I : Finset ι)
    {V h B P H G : ℝ} (vp : 0<V) (hp : 0<h) (bp : 0≤B) (pp : 0≤P) (Hp : 0≤H)
    (Q J : ι→ℝ) :
    let T:=h*V^(1/6000:ℝ)
    let rad:=h*V*V^(1/12000:ℝ)
    (I.card:ℝ)*(V^2*rad)≤G*T*V^(3-1/24000:ℝ) →
    (∀ i∈I,Q i≤H*T*rad*V^(2-2/24000:ℝ)) →
    (∀ i∈I,J i≤T*B*(h*V)*V^2+P*Q i) →
    (∑ i∈I,J i)≤(G*(B+P*H))*T*rad*V^(2-1/24000:ℝ) := by
  intro T rad start var comp
  have poweq : V^(1/12000:ℝ)*V^(2-2/24000:ℝ)=V^2:=by
    rw [←Real.rpow_add vp,show (1/12000:ℝ)+(2-2/24000)=2 by norm_num,Real.rpow_two]
  apply (macro_flank_variance_sum I vp hp (add_nonneg bp (mul_nonneg pp Hp)) J start ?_).2
  intro i hi
  apply (comp i hi).trans
  have e : T*B*(h*V)*V^2=B*T*rad*V^(2-2/24000:ℝ):=by
    dsimp only [rad]
    linear_combination -T*B*h*V*poweq
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left (var i hi) pp]
end KS.Stability
