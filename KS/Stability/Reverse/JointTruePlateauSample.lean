import KS.Stability.Reverse.JointCenteredSample
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- The measured physical flank sample stays inside the same plateau error:
the kernel is nonnegative, has mass one and vanishes off the observed window. -/
theorem reverse_joint_true_plateau_sample (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (r : ℝ) (hr : r≠0) {t : ℝ} (ht : 0<t) (x v E : ℝ)
    (cap : ∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → |physicalKSHeightSlope φ hφ t y-v|≤E) :
    |physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel r hr) x) t-v|≤E := by
  let ρ := physicalFlankKernel r hr
  let K := fun y => (ρ (x-y)).re
  let U := physicalKSHeightSlope φ hφ t
  obtain ⟨_,_,kp,mass,off⟩ := physicalFlankKernel_spec r hr
  have Kp (y : ℝ) : 0≤K y := kp _
  have Ki : Integrable K := ((centeredLinearizedHeightKernel ρ x).integrable (μ:=volume)).re.congr
    (Eventually.of_forall fun y => by dsimp only [K]; rw [centeredLinearizedHeightKernel_apply]; rfl)
  have Km : (∫ y,K y)=1 := (integral_sub_left_eq_self (fun q : ℝ => (ρ q).re) volume x).trans mass
  have cK : Continuous K := (Complex.continuous_re.comp ρ.continuous).comp (continuous_const.sub continuous_id)
  have cU : Continuous U := (physicalKSHeightSlope_space_contDiff_four φ hφ ht).continuous
  have dom (y : ℝ) : |K y*(U y-v)|≤E*K y := by
    rw [abs_mul,abs_of_nonneg (Kp y),mul_comm E]
    by_cases h : r⁻¹*(x-y)∈Icc (1:ℝ) 2
    · exact mul_le_mul_of_nonneg_left (cap y h) (Kp y)
    · have hK : K y=0 := by dsimp only [K,ρ]; rw [off _ h]; rfl
      rw [hK,zero_mul,zero_mul]
  have major := Ki.const_mul E
  have fi : Integrable (fun y => K y*(U y-v)) := major.mono' (cK.mul (cU.sub continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using dom y)
  change |(∫ y,(centeredLinearizedHeightKernel ρ x y).re*U y)-v|≤_
  simp_rw [centeredLinearizedHeightKernel_apply]
  change |(∫ y,K y*U y)-v|≤_
  have split : (fun y => K y*U y)=(fun y => K y*(U y-v)+K y*v) := by funext y; ring
  rw [split,integral_add fi (Ki.mul_const v),integral_mul_const,Km,one_mul,add_sub_cancel_right]
  calc
    _ ≤ ∫ y,E*K y := by
      rw [←Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le major (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using dom y)
    _ = _ := by rw [integral_const_mul,Km,mul_one]

/-- On a strong jump, the actual nonlinear floor returns the actual measured
half-jump. Both scalar starting errors are paid by the two true flank plateaux. -/
theorem reverse_joint_true_plateau_parameters (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (r K A ms E ξ : ℝ) (hr : 0<r) (hK : 0<K) (hA : 4*K≤A) (err : E≤A/2)
    {t : ℝ} (ht : 0<t)
    (left : ∀ y,r⁻¹*(ξ-y)∈Icc (1:ℝ) 2 → |physicalKSHeightSlope φ hφ t y-(ms+A)|≤E)
    (right : ∀ y,(-r)⁻¹*(ξ-y)∈Icc (1:ℝ) 2 → |physicalKSHeightSlope φ hφ t y-(ms-A)|≤E) :
    |physicalTwoFlankCenter φ hφ r hr t ξ-ms|≤E ∧ |physicalTwoFlankAmplitude φ hφ r hr K t ξ-A|≤E := by
  let L := physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel r hr.ne') ξ) t
  let R := physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel (-r) (neg_ne_zero.mpr hr.ne')) ξ) t
  let J := (L-R)/2
  have lb : |L-(ms+A)|≤E := reverse_joint_true_plateau_sample φ hφ r hr.ne' ht ξ (ms+A) E left
  have rb : |R-(ms-A)|≤E := reverse_joint_true_plateau_sample φ hφ (-r) (neg_ne_zero.mpr hr.ne') ht ξ (ms-A) E right
  have hmid : |(L+R)/2-ms|≤E := by
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp lb).1,(abs_le.mp lb).2,(abs_le.mp rb).1,(abs_le.mp rb).2]
  have hj : |J-A|≤E := by
    dsimp only [J]; apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp lb).1,(abs_le.mp lb).2,(abs_le.mp rb).1,(abs_le.mp rb).2]
  refine ⟨hmid,?_⟩
  change |K*flankAmplitudeFloor (J/K)-A|≤E
  have large : 2≤J/K := (le_div_iff₀ hK).2 (by linarith only [hA,err,(abs_le.mp hj).1])
  rw [flankAmplitudeFloor_on_large large,show K*(J/K)=J by field_simp]
  exact hj
end KS.Stability
