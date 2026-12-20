import KS.Stability.Flanks.StartupPower
open Set Filter MeasureTheory
namespace KS.Stability

/-- Summing the two-wing variance over the counted receiver schedule
loses exactly 1/24000 of the individual 2/24000 saving. -/
theorem macro_flank_variance_sum {ι : Type*} (I : Finset ι) {V h B G : ℝ} (vp : 0<V)
    (hp : 0<h) (bp : 0≤B) (Q : ι→ℝ) :
    let T:=h*V^(1/6000:ℝ)
    let rad:=h*V*V^(1/12000:ℝ)
    (I.card:ℝ)*(V^2*rad)≤G*T*V^(3-1/24000:ℝ) →
    (∀ i∈I,Q i≤B*T*rad*V^(2-2/24000:ℝ)) →
    (I.card:ℝ)≤G*V^(1/24000:ℝ) ∧ (∑ i∈I,Q i)≤(G*B)*T*rad*V^(2-1/24000:ℝ) := by
  intro T rad start each
  have pos : 0<V^2*rad:=by dsimp only [rad];positivity
  have powers : V^(1/6000:ℝ)*V^(3-1/24000:ℝ)=V^(1/24000:ℝ)*V^2*V*V^(1/12000:ℝ):=by
    conv_rhs => rw [←Real.rpow_natCast V 2,←Real.rpow_add vp];arg 1;arg 2;rw [←Real.rpow_one V]
    rw [←Real.rpow_add vp,←Real.rpow_add vp,←Real.rpow_add vp];congr 1;norm_num
  have cap : (I.card:ℝ)≤G*V^(1/24000:ℝ):=by
    apply (le_of_mul_le_mul_right _ pos)
    exact start.trans_eq (by dsimp only [T,rad];linear_combination G*h*powers)
  have pay : 0≤B*T*rad*V^(2-2/24000:ℝ):=by dsimp only [T,rad];positivity
  refine ⟨cap,?_⟩
  calc
    _ ≤ ∑ _i∈I,B*T*rad*V^(2-2/24000:ℝ):=Finset.sum_le_sum each
    _ = (I.card:ℝ)*(B*T*rad*V^(2-2/24000:ℝ)):=by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right cap pay).trans_eq (by
      have ex : V^(1/24000:ℝ)*V^(2-2/24000:ℝ)=V^(2-1/24000:ℝ):=by rw [←Real.rpow_add vp];congr 1;norm_num
      linear_combination G*B*T*rad*ex)
end KS.Stability
