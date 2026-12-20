import KS.Stability.Ritz.ModeLedgerHalfEnergy
import KS.Stability.Reverse.JointSchurFreeMargin
open Set MeasureTheory Filter
namespace KS.Stability.RitzModeLedger

noncomputable def parityPart (σ : ℝ) (f : ℝ→ℝ) (x : ℝ) : ℝ := (f x + σ*f (-x))/2

theorem parity_weight_split (W f : ℝ→ℝ) (wm : Measurable W) (fm : Measurable f)
    (even : ∀ x,W (-x)=W x) (hi : Integrable (fun x=>W x*(f x)^2)) :
    (∫ x,W x*(f x)^2)=2*((∫ x,W x*(parityPart 1 f x)^2 ∂ritzHalfMeasure)+
      (∫ x,W x*(parityPart (-1) f x)^2 ∂ritzHalfMeasure)) := by
  let h:=fun x=>W x*(f x)^2
  have negI : Integrable (fun x=>h (-x)) := by
    exact memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hi).comp_measurePreserving
      (Measure.measurePreserving_neg (volume : Measure ℝ)))
  have cap (σ : ℝ) (hs : σ=1 ∨ σ= -1) : Integrable (fun x=>W x*(parityPart σ f x)^2) := by
    apply (hi.norm.add negI.norm).mono'
    · unfold parityPart
      fun_prop
    filter_upwards with x
    change ‖W x*(parityPart σ f x)^2‖≤‖W x*(f x)^2‖+‖W (-x)*(f (-x))^2‖
    simp only [even,Real.norm_eq_abs,abs_mul,abs_pow, sq_abs,←mul_add]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rcases hs with rfl|rfl <;> dsimp only [parityPart] <;> nlinarith only [sq_nonneg (f x+f (-x)),sq_nonneg (f x-f (-x))]
  have tot := intervalIntegral.integral_Iic_add_Ioi (b:=(0:ℝ)) hi.integrableOn hi.integrableOn
  have reflection_eq := integral_comp_neg_Ioi (0:ℝ) h
  rw [neg_zero] at reflection_eq
  change _=2*((∫ x in Ioi (0:ℝ),_)+(∫ x in Ioi (0:ℝ),_))
  rw [←tot,←reflection_eq,←integral_add negI.integrableOn hi.integrableOn,
      ←integral_add (cap 1 (Or.inl rfl)).integrableOn (cap (-1) (Or.inr rfl)).integrableOn,←integral_const_mul]
  apply integral_congr_ae;filter_upwards with x
  dsimp only [h,parityPart];rw [even];ring

end KS.Stability.RitzModeLedger
