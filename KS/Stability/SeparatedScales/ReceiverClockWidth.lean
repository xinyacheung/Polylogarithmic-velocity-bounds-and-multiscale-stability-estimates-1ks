import KS.Stability.SeparatedScales.ReceiverClockBox
open Set MeasureTheory Filter
namespace KS.Stability

/-- The gate's endpoint energy sees only the moving cutoff mass, independently
of how wide the fixed laboratory integration box is under the wall drift. -/
theorem separated_scale_receiver_clock_width {z r l u:ℝ} (rp:0<r) (lu:l≤u)
    (η:ℝ→ℝ) (cη:Continuous η) (range:∀ x,η x∈Icc (0:ℝ) 1) (out:∀ x,2< |x| → η x=0) :
    let ψ:=fun x=>η ((x-z)/r)
    (∫ x in l..u,(ψ x)^2)≤4*r := by
  intro ψ
  let I:=Icc (z-2*r) (z+2*r)
  let g:=I.indicator (fun _:ℝ=>(1:ℝ))
  have gI:Integrable g:=by
    apply (integrable_indicator_iff measurableSet_Icc).mpr
    exact continuous_const.integrableOn_Icc
  have cmp (x:ℝ): (ψ x)^2≤g x:=by
    by_cases h:x∈I
    · rw [show g x=1 from indicator_of_mem h _];exact pow_le_one₀ (range _).1 (range _).2
    · have off:2*r< |x-z|:=lt_of_not_ge (fun e=>h ⟨by linarith only [(abs_le.mp e).1],by linarith only [(abs_le.mp e).2]⟩)
      simp [g,indicator_of_notMem h,ψ,out ((x-z)/r) (by rw [abs_div,abs_of_pos rp,lt_div_iff₀ rp];exact off)]
  have g0(x:ℝ):0≤g x:=indicator_nonneg (fun _ _=>zero_le_one) x
  have cψ : Continuous ψ:=cη.comp ((continuous_id.sub continuous_const).div_const r)
  calc
    _ ≤ ∫ x in l..u,g x:=intervalIntegral.integral_mono lu ((cψ.pow 2).intervalIntegrable ..) gI.intervalIntegrable cmp
    _ ≤ ∫ x,g x:=by rw [intervalIntegral.integral_of_le lu];exact setIntegral_le_integral gI (Eventually.of_forall g0)
    _ = 4*r:=by
      rw [show (∫ x,g x)=∫ x in I,(1:ℝ) from integral_indicator measurableSet_Icc,integral_const]
      simp only [I,Measure.restrict_apply_univ,measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith : 0≤z+2*r-(z-2*r)),smul_eq_mul,mul_one]
      ring

end KS.Stability

