import KS.Stability.Localization.BurgersContactPrice
open Set MeasureTheory Filter
namespace KS.Stability
/-- Gibbs mass on a strict-contact collar. The derivative support has
smaller contact height than the fixed positive-volume inner set; hence
the integrated ring cost divided by the partition mass is O(τ). -/
theorem local_contact_ring_price {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (inner : Set Z) (mi : MeasurableSet inner)
    (b χ F r : Z → ℝ) (a τ : ℝ) (ht : 0<τ) (hi : 0<μ.real inner)
    (w : Integrable (fun z => χ z*Real.exp (F z/τ)) μ)
    (nn : ∀ᵐ z ∂μ,0≤χ z) (core : ∀ z∈inner,1≤χ z ∧ a≤F z)
    (ring : ∀ᵐ z ∂μ,r z≠0 → F z≤a)
    (cb : ∀ᵐ z ∂μ,|r z|≤b z) (bi : Integrable b μ)
    (ri : Integrable (fun z => Real.exp (F z/τ)*r z) μ) :
    let mass := ∫ z,χ z*Real.exp (F z/τ) ∂μ
    0<mass ∧ τ*|∫ z,Real.exp (F z/τ)*r z ∂μ|/mass≤τ*(∫ z,b z ∂μ)/μ.real inner := by
  intro mass
  let L := Real.exp (a/τ)
  have lp : 0<L := Real.exp_pos _
  have low : (μ.real inner)*L≤mass := by
    have H := integral_mono_ae ((integrable_const L).indicator mi) w (nn.mono fun z hz => by
      by_cases h : z∈inner
      · rw [indicator_of_mem h]; have C := core z h
        exact (show L=1*L from (one_mul _).symm).le.trans (mul_le_mul C.1 (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right C.2 ht.le)) lp.le (zero_le_one.trans C.1))
      · rw [indicator_of_notMem h]; exact mul_nonneg hz (Real.exp_pos _).le)
    simpa only [integral_indicator mi,setIntegral_const,smul_eq_mul] using H
  have mp : 0<mass := (mul_pos hi lp).trans_le low
  refine ⟨mp,?_⟩
  have top := integral_mono_ae ri.abs (bi.const_mul L) (by
    filter_upwards [ring,cb] with z h fee
    change |Real.exp (F z/τ)*r z|≤L*b z
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    by_cases zero : r z=0
    · rw [zero,abs_zero,mul_zero]
      exact mul_nonneg lp.le ((abs_nonneg _).trans fee)
    · exact mul_le_mul (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (h zero) ht.le)) fee (abs_nonneg _) lp.le)
  rw [integral_const_mul] at top
  have N := norm_integral_le_integral_norm (μ:=μ) (fun z => Real.exp (F z/τ)*r z)
  simp only [Real.norm_eq_abs] at N
  have ib : 0≤∫ z,b z ∂μ := integral_nonneg_of_ae (cb.mono fun z h => (abs_nonneg _).trans h)
  apply (div_le_div_iff₀ mp hi).mpr
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (N.trans top) ht.le) hi.le,
    mul_le_mul_of_nonneg_left low (mul_nonneg ht.le ib)]
end KS.Stability
