import KS.Stability.PhysicalSpace.FlankFourthSpatialDerivative
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal BigOperators
namespace KS.Stability

/-- 5158's corrected shape clock, after the sum of the actual relative
curvature integrals has been paid. All windows use the same physical
background. Taking their union does not require a second label count. -/
theorem actual_deep_wing_shape_clock {ι : Type*} (I : Finset ι)
    (φ : H1) (realφ : star (h1ToL2 φ)=h1ToL2 φ)
    (a b M κ amp C : ℝ) (_ab : a≤b) (M1 : 1≤M) (ap : 0<amp)
    (s f l r : ι → ℝ) (ψ S : ι → ℝ → ℝ → ℝ) (A : ι → ℝ → ℝ)
    (active : ι → Set ℝ) (activeMeas : ∀ i∈I,MeasurableSet (active i))
    (interval : ∀ i∈I,l i≤r i) (measA : ∀ i∈I,Measurable (A i)) :
    let U := physicalKSHeightSlope φ realφ
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    let costs := fun i t => ∫ x in l i..r i,
      (deriv (deriv (fun y => ψ i t y*(U t y-S i t y))) x)^2
    let price := fun i => (Ioc (s i) (f i)).indicator (costs i)
    let bad := {t : ℝ | ∃ i∈I,t∈Ioc (s i) (f i) ∧ t∈active i ∧ (A i t)^3*M^(-30*κ)≤costs i t}
    (∀ i∈I,Measurable (costs i)) →
    (∀ i∈I,Integrable (price i) μ) →
    (∀ i∈I,∀ t∈Ioc (s i) (f i),t∈active i → amp*M^(1-κ)≤A i t) →
    (∑ i∈I,∫ t,price i t ∂μ)≤C*(b-a)*M^(3-60*κ) →
    MeasurableSet bad ∧ μ.real bad≤(C/amp^3)*(b-a)*M^(-27*κ) := by
  classical
  intro U μ costs price bad hc hi lower total
  let mass := fun t => ∑ i∈I,price i t
  let level := amp^3*M^(3-33*κ)
  have Mp := zero_lt_one.trans_le M1
  have lp : 0<level := mul_pos (pow_pos ap _) (Real.rpow_pos_of_pos Mp _)
  have pos (i : ι) (hi : i∈I) (t : ℝ) : 0≤price i t := by
    by_cases ht : t∈Ioc (s i) (f i)
    · rw [show price i t=costs i t from indicator_of_mem ht _]
      exact intervalIntegral.integral_nonneg (interval i hi) (fun _ _ => sq_nonneg _)
    · rw [show price i t=0 from indicator_of_notMem ht _]
  have bl : bad⊆{t | level≤mass t} := by
    rintro t ⟨i,hi,ht,hactive,shape⟩
    change level≤mass t
    have low := pow_le_pow_left₀ (by positivity : 0≤amp*M^(1-κ)) (lower i hi t ht hactive) 3
    have bound := mul_le_mul_of_nonneg_right low (Real.rpow_nonneg Mp.le (-30*κ))
    have conv : (amp*M^(1-κ))^3*M^(-30*κ)=level := by
      dsimp only [level]
      rw [mul_pow,←Real.rpow_natCast (M^(1-κ)) 3,←Real.rpow_mul Mp.le,mul_assoc,←Real.rpow_add Mp]
      congr 2
      push_cast
      ring
    rw [conv] at bound
    rw [←show price i t=costs i t from indicator_of_mem ht _] at shape
    exact (bound.trans shape).trans (Finset.single_le_sum (fun j hj => pos j hj t) hi)
  have bm : MeasurableSet bad := by
    have eq : bad=⋃ i∈I,(Ioc (s i) (f i))∩(active i∩{t : ℝ | (A i t)^3*M^(-30*κ)≤costs i t}) := by
      ext t
      simp only [bad,mem_ofPred_eq,mem_iUnion,mem_inter_iff]
      constructor
      · rintro ⟨i,hi,ht,ha,hb⟩
        exact ⟨i,hi,ht,ha,hb⟩
      · rintro ⟨i,hi,ht,ha,hb⟩
        exact ⟨i,hi,ht,ha,hb⟩
    rw [eq]
    exact I.measurableSet_biUnion (fun i hi => measurableSet_Ioc.inter
      ((activeMeas i hi).inter (measurableSet_le ((measA i hi).pow_const 3 |>.mul_const _) (hc i hi))))
  have ht : Integrable mass μ := integrable_finsetSum I hi
  have nn : 0≤ᵐ[μ] mass := Eventually.of_forall (fun t => Finset.sum_nonneg (fun i hi => pos i hi t))
  have muF : μ Set.univ≠∞ := by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have smaller := measureReal_mono (μ:=μ) bl (ne_top_of_le_ne_top muF (measure_mono (subset_univ _)))
  have upper := (mul_le_mul_of_nonneg_left smaller lp.le).trans (mul_meas_ge_le_integral_of_nonneg nn ht _)
  have eq : (∫ t,mass t ∂μ)=∑ i∈I,∫ t,price i t ∂μ := integral_finsetSum I hi
  rw [eq] at upper
  refine ⟨bm,(le_div_iff₀ lp).2 (by simpa only [mul_comm] using upper.trans total) |>.trans_eq ?_⟩
  dsimp only [level]
  rw [div_eq_mul_inv, mul_inv,←Real.rpow_neg Mp.le]
  calc
    _ = (C*(amp^3)⁻¹)*(b-a)*(M^(3-60*κ)*M^(-(3-33*κ))) := by ring
    _ = _ := by
      rw [←Real.rpow_add Mp,show (3-60*κ)+ -(3-33*κ)= -27*κ by ring,div_eq_mul_inv]

end KS.Stability
