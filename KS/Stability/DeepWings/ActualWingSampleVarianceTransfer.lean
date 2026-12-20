import KS.Stability.Reverse.JointActualSampleHeight

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- Move the measured wing variance from an envelope platform to the
actual sampled end state. The same positive physical kernel supplies
the square control, so the change of center costs only the width
factor and no new velocity fluctuation. -/
theorem actual_deep_wing_sampled_variance_transfer (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {t r x c d m B W : ℝ} (tp : 0<t) (rp : r≠0) (cd : c≤d) (Bp : 0≤B)
    (ζ : ℝ→ℝ) (ζc : Continuous ζ) (ζp : ∀ y∈Icc c d,0≤ζ y)
    (support : ∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → y∈Ioo c d ∧ 1≤ζ y)
    (cap : ∀ z,|(unitFlankKernel z).re|≤B)
    (width : (∫ y in c..d,ζ y)≤W) :
    let U := physicalKSHeightSlope φ hφ t
    let s := physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel r rp) x) t
    let Q := ∫ y in c..d,ζ y*(U y-m)^2
    (s-m)^2≤B*|r|⁻¹*Q ∧
    (∫ y in c..d,ζ y*(U y-s)^2)≤(2+2*W*(B*|r|⁻¹))*Q := by
  intro U s Q
  let ρ := physicalFlankKernel r rp
  let K := fun y=>(ρ (x-y)).re
  let d₀ := fun y=>U y-m
  obtain ⟨_,_,K₀,mass,off⟩:=physicalFlankKernel_spec r rp
  have Kc : Continuous K := Complex.reCLM.continuous.comp (ρ.continuous.comp
    (continuous_const.sub continuous_id))
  have uc : Continuous U := (physicalKSHeightSlope_space_contDiff_four φ hφ tp).continuous
  have dc : Continuous d₀ := uc.sub continuous_const
  have zero_out (y : ℝ) (hy : y∉Ioc c d) : K y=0 := by
    change (ρ (x-y)).re=0
    rw [show ρ (x-y)=0 from off _ (fun h=>hy (Ioo_subset_Ioc_self (support y h).1)),Complex.zero_re]
  have cc : HasCompactSupport K :=
    HasCompactSupport.intro (K:=Icc c d) isCompact_Icc
      (fun y hy=>zero_out y (fun h=>hy (Ioc_subset_Icc_self h)))
  have ki : Integrable K := Kc.integrable_of_hasCompactSupport cc
  have mulI (f : ℝ→ℝ) (fc : Continuous f) : Integrable (fun y=>K y*f y) :=
    (Kc.mul fc).integrable_of_hasCompactSupport cc.mul_right
  have I : (∫ y,K y)=1 := (integral_sub_left_eq_self (fun z : ℝ=>(ρ z).re) volume x).trans mass
  have sdef : s=∫ y,K y*U y := by
    dsimp only [s, physicalKSFlankSample]
    simp_rw [centeredLinearizedHeightKernel_apply]
    rfl
  have dI := mulI d₀ dc
  have dd : (∫ y,K y*d₀ y)=s-m := by
    simp_rw [d₀,mul_sub]
    rw [integral_sub (mulI U uc) (ki.mul_const m),integral_mul_const,I,one_mul,sdef]
  let e := s-m
  have Cauchy : e^2≤∫ y,K y*(d₀ y)^2 := by
    have nonneg : 0≤∫ y,K y*(d₀ y-e)^2 :=
      integral_nonneg (fun y=>mul_nonneg (K₀ (x-y)) (sq_nonneg _))
    have same (y : ℝ) : K y*(d₀ y-e)^2 =
        K y*(d₀ y)^2-(2*e)*(K y*d₀ y)+e^2*K y := by ring
    simp_rw [same] at nonneg
    have first := mulI (fun y=>(d₀ y)^2) (dc.pow 2)
    have middle := dI.const_mul (2*e)
    have outer := ki.const_mul (e^2)
    have h₁ := integral_add (first.sub middle) outer
    have h₂ := integral_sub first middle
    change (∫ y,K y*(d₀ y)^2-(2*e)*(K y*d₀ y)+e^2*K y)=
      (∫ y,K y*(d₀ y)^2-(2*e)*(K y*d₀ y))+(∫ y,e^2*K y) at h₁
    change (∫ y,K y*(d₀ y)^2-(2*e)*(K y*d₀ y))=
      (∫ y,K y*(d₀ y)^2)-(∫ y,(2*e)*(K y*d₀ y)) at h₂
    rw [h₁,h₂,integral_const_mul,integral_const_mul,I,dd,show s-m=e from rfl] at nonneg
    nlinarith only [nonneg]
  have kernel (y : ℝ) : K y≤B*|r|⁻¹ := by
    change (scaleFlankKernel unitFlankKernel r rp (x-y)).re≤_
    rw [scaleFlankKernel_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have b := (le_abs_self _).trans (cap (r⁻¹*(x-y)))
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left b (inv_nonneg.mpr (abs_nonneg r))
  have Qcap : (∫ y,K y*(d₀ y)^2)≤B*|r|⁻¹*Q := by
    have eq : (∫ y in Ioc c d,K y*(d₀ y)^2)=∫ y,K y*(d₀ y)^2 :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy=>by rw [zero_out y hy,zero_mul])
    rw [←eq,←intervalIntegral.integral_of_le cd,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on cd ((Kc.mul (dc.pow 2)).intervalIntegrable _ _)
      ((ζc.mul (dc.pow 2)).const_mul _ |>.intervalIntegrable _ _)
    intro y hy
    change K y*(d₀ y)^2≤B*|r|⁻¹*(ζ y*(d₀ y)^2)
    by_cases h : r⁻¹*(x-y)∈Icc (1:ℝ) 2
    · have h₁ := mul_le_mul_of_nonneg_right (kernel y) (sq_nonneg (d₀ y))
      have h₂ := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (sq_nonneg (d₀ y)) (support y h).2)
        (mul_nonneg Bp (inv_nonneg.mpr (abs_nonneg r)))
      exact h₁.trans h₂
    · rw [show K y=0 from by change (ρ (x-y)).re=0; rw [off _ h,Complex.zero_re],zero_mul]
      exact mul_nonneg (mul_nonneg Bp (inv_nonneg.mpr (abs_nonneg r)))
        (mul_nonneg (ζp y hy) (sq_nonneg _))
  have ec : e^2≤B*|r|⁻¹*Q := Cauchy.trans Qcap
  have Wp : 0≤W := (intervalIntegral.integral_nonneg cd ζp).trans width
  refine ⟨ec,?_⟩
  have mpt (y : ℝ) (hy : y∈Icc c d) :
      ζ y*(U y-s)^2≤2*(ζ y*(d₀ y)^2)+(2*e^2)*ζ y := by
    have h : (U y-s)^2≤2*(d₀ y)^2+2*e^2 := by
      dsimp only [d₀,e]
      nlinarith only [sq_nonneg ((U y-m)+(s-m))]
    have h' := mul_le_mul_of_nonneg_left h (ζp y hy)
    nlinarith only [h']
  have big := intervalIntegral.integral_mono_on (μ:=volume) cd
    ((ζc.mul ((uc.sub continuous_const).pow 2)).intervalIntegrable c d)
    ((((ζc.mul (dc.pow 2)).const_mul 2).add (ζc.const_mul (2*e^2))).intervalIntegrable c d) mpt
  change _ ≤ (2+2*W*(B*|r|⁻¹))*Q
  change (∫ y in c..d,ζ y*(U y-s)^2)≤∫ y in c..d,2*(ζ y*(d₀ y)^2)+(2*e^2)*ζ y at big
  rw [intervalIntegral.integral_add (μ:=volume) (f:=fun y => 2*(ζ y*(d₀ y)^2))
    (g:=fun y => (2*e^2)*ζ y) ((ζc.mul (dc.pow 2)).const_mul 2 |>.intervalIntegrable c d)
    ((ζc.const_mul (2*e^2)).intervalIntegrable c d),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at big
  change (∫ y in c..d,ζ y*(U y-s)^2)≤2*Q+2*e^2*(∫ y in c..d,ζ y) at big
  have A := mul_le_mul_of_nonneg_left width (show 0≤2*e^2 by positivity)
  have D := mul_le_mul_of_nonneg_left ec (show 0≤2*W by positivity)
  linarith only [big,A,D,show (2+2*W*(B*|r|⁻¹))*Q=2*Q+(2*W)*(B*|r|⁻¹*Q) by ring]

end KS.Stability
