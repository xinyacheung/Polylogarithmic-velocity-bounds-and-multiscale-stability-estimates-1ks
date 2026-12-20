import KS.Stability.Reverse.ActualWeightedZeroJet
import KS.Stability.Estimates.WeakTestDensityLimit

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- Change from the normalized physical test to the genuine cell energy for
any one multiplier, with its sign and the physical wall Jacobian intact. -/
theorem reverse_physical_weighted_pair (B : C(ℝ,ℝ)) (p D Z : CellL2)
    (H : C1ZeroExtension (ancestorExp B p) D Z) (l w : ℝ) (hw : 0<w)
    (F : ℝ → ℝ) :
    let Y := fun x : ℝ => (Real.sqrt w)⁻¹*jetRep Z ((x-l)/w)
    (∫ x,F x*(Y x)^2) =
      roughCellPair (fun y => F (l+w*y)*Real.exp (2*B y)) p p := by
  intro Y
  let G := fun y : ℝ => F (l+w*y)*(jetRep Z y)^2
  have E (x : ℝ) : F x*(Y x)^2=(Ioc l (l+w)).indicator
      (fun x => (Real.sqrt w)⁻¹^2*G ((x-l)/w)) x := by
    by_cases h : x∈Ioc l (l+w)
    · rw [indicator_of_mem h]
      dsimp only [Y,G]
      rw [show l+w*((x-l)/w)=x by field_simp; ring,mul_pow]
      ring
    · have h' : (x-l)/w≤0 ∨ 1≤(x-l)/w := by
        by_cases k : x≤l
        · exact Or.inl (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr k) hw.le)
        · apply Or.inr
          apply (le_div_iff₀ hw).mpr
          have j : l+w≤x := le_of_not_ge (fun hx => h ⟨lt_of_not_ge k,hx⟩)
          linarith
      simp only [indicator_of_notMem h,Y,(H.outside _ h').1,mul_zero,zero_pow (by decide : 2≠0)]
  simp_rw [E]
  rw [integral_indicator measurableSet_Ioc,←intervalIntegral.integral_of_le (le_add_of_nonneg_right hw.le),
    intervalIntegral.integral_const_mul,wall_integral_change l w hw G,inv_pow,Real.sq_sqrt hw.le,
    ←mul_assoc,inv_mul_cancel₀ hw.ne',one_mul,intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae (μ := cellMeasure)
  filter_upwards [H.valueRep,cell_mulC_ae (ancestorExpC B) p] with y A V
  change (ancestorExp B p) y=jetRep Z y at A
  dsimp only [G]
  rw [←A]
  unfold ancestorExp
  rw [V]
  change F (l+w*y)*(Real.exp (B y)*p y)^2=F (l+w*y)*Real.exp (2*B y)*(p y*p y)
  rw [two_mul,Real.exp_add]
  ring
end KS.Stability
