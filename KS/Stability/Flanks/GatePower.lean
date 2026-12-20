import KS.Stability.Flanks.GatedDissipation
open Set Filter MeasureTheory
namespace KS.Stability

/-- After summing all actual windows, the extra activation derivative
spends exactly the small amplitude loss θ from the measured jump.
Neither the number of threshold crossings nor a time-dependent
coefficient enters the resulting exponent. -/
theorem macro_flank_gate_power {ι : Type*} (I : Finset ι)
    {M W T θ β β₀ β₁ β₂ amp ν C₀ C₁ C₂ K : ℝ} (M1 : 1≤M) (wp : 0<W)
    (tp : 0≤T) (ap : 0<amp) (vp : 0<ν) (k0 : 0≤K)
    (c0 : 0≤C₀) (c1 : 0≤C₁) (c2 : 0≤C₂)
    (b0 : β≤β₀) (b1 : β≤β₁) (b2 : β+θ≤β₂)
    (Q init price J : ι→ℝ)
    (balance : ∀ i∈I,ν*Q i ≤ init i+price i+(2/(amp*M^(1-θ)))*(K*M^2/W)*J i)
    (start : ∑ i∈I,init i≤C₀*T*M^(3-β₀))
    (cost : ∑ i∈I,price i≤C₁*T*M^(3-β₁))
    (ref : ∑ i∈I,J i≤C₂*T*W*M^(2-β₂)) :
    ∑ i∈I,Q i≤((C₀+C₁+2*K*C₂/amp)/ν)*T*M^(3-β) := by
  have mp:=zero_lt_one.trans_le M1
  let L:=(2/(amp*M^(1-θ)))*(K*M^2/W)
  have lp : 0≤L:=by dsimp only [L];positivity
  have sum:=Finset.sum_le_sum balance
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at sum
  change ν*(∑ i∈I,Q i)≤(∑ i∈I,init i)+(∑ i∈I,price i)+L*(∑ i∈I,J i) at sum
  have up : L*(C₂*T*W*M^(2-β₂))=(2*K*C₂/amp)*T*M^(3-(β₂-θ)):=by
    dsimp only [L]
    have powers : M^2*M^(2-β₂)*(M^(1-θ))⁻¹=M^(3-(β₂-θ)):=by
      rw [←Real.rpow_natCast M 2,←Real.rpow_neg mp.le,←Real.rpow_add mp,←Real.rpow_add mp]
      congr 1;push_cast;ring
    calc
      _ = (2*K*C₂/amp)*T*(M^2*M^(2-β₂)*(M^(1-θ))⁻¹) := by field_simp
      _ = _ := by rw [powers]
  have Jp:=(mul_le_mul_of_nonneg_left ref lp).trans_eq up
  have weak (B d : ℝ) (bp : 0≤B) (small : β≤d) : B*T*M^(3-d)≤B*T*M^(3-β):=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le M1 (by linarith)) (mul_nonneg bp tp)
  have all:=sum.trans (add_le_add (add_le_add (start.trans (weak _ _ c0 b0)) (cost.trans (weak _ _ c1 b1)))
    (Jp.trans (weak _ _ (by positivity) (by linarith only [b2]))))
  have div:= (le_div_iff₀ vp).mpr (show (∑ i∈I,Q i)*ν≤_ from (mul_comm ..).trans_le all)
  exact div.trans_eq (by ring)
end KS.Stability
