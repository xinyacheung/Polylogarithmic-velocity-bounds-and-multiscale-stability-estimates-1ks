import KS.Stability.SeparatedScales.ReceiverLongWingPowers

open Set Filter
namespace KS.Stability

/-- At the physical parabolic scale, the previously measured macro half-jump
supplies the amplitude precision of the minimizing-phase lemma. Its entire
normalized curvature interval lies inside the measured larger plateau. -/
theorem separated_scale_receiver_clock_precision {M g θ b k : ℝ}
    (hm : 1≤M) (macroAmp : M^(1-g)/16≤k^3)
    (loss : g≤3*θ) (extent : 6*θ≤b) :
    let r:=M^(-(1/3:ℝ))
    let τ:=M^(-3*θ)
    τ≤16*k^3*r^3 ∧ τ⁻¹^2≤M^b := by
  intro r τ
  have vp:=zero_lt_one.trans_le hm
  have r3 : r^3=M⁻¹:=by
    dsimp only [r]
    rw [←Real.rpow_natCast _ 3,←Real.rpow_mul vp.le]
    norm_num [Real.rpow_neg_one]
  have loss' : M^(-3*θ)≤M^(-g):=Real.rpow_le_rpow_of_exponent_le hm (by linarith only [loss])
  have id : M^(-g)*M=M^(1-g):=by
    calc M^(-g)*M=M^(-g)*M^(1:ℝ):=by rw [Real.rpow_one]
         _=M^(1-g):=by rw [←Real.rpow_add vp];congr 1;ring
  constructor
  · rw [r3,←div_eq_mul_inv,le_div_iff₀ vp]
    exact (mul_le_mul_of_nonneg_right loss' vp.le).trans (by rw [id];linarith only [macroAmp])
  · dsimp only [τ]
    rw [←Real.rpow_neg vp.le,←Real.rpow_natCast _ 2,←Real.rpow_mul vp.le]
    exact Real.rpow_le_rpow_of_exponent_le hm (by push_cast;linarith only [extent])

end KS.Stability

