import KS.Stability.Reverse.JointFlankMoments

open Set Filter MeasureTheory SchwartzMap

namespace KS.Stability

/-- The Galilean material derivative of the same physical flank sample costs
only the local relative velocity. In its quadratic flux the entire constant
drift cancels exactly, including its cross term. -/
theorem reverse_joint_flank_material_drift (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : r ≠ 0) {t : ℝ}
    (ht : 0 < t) (x M speed : ℝ) (mp : 0≤M) (hU : ∀ y, r⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 →
      |physicalKSHeightSlope φ hφ t y-speed| ≤ M) :
    let V := physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel r hr) x)
    let Vx := fun z => physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel r hr) z) t
    let c := fun j => ∫ y, |(schwartzDerivative j unitFlankKernel y).re|
    |deriv V t+speed*deriv Vx x| ≤ M*(|r|⁻¹)^4*c 4 + M*(|r|⁻¹)^2*c 2 + M^2* |r|⁻¹*c 1/2 := by
  dsimp only
  let ρ := physicalFlankKernel r hr
  let U := physicalKSHeightSlope φ hφ t
  let f := fun j y => (iteratedDeriv j (ρ : ℝ → ℂ) (x-y)).re*U y
  have fi (n : ℕ) : Integrable (f n) := by
    let ψ := centeredLinearizedHeightKernel (schwartzDerivative n ρ) x
    have H := integrable_schwartz_mul_L2 ψ (h1D1 (globalHeightTimeExtend φ hφ t))
    refine ((H.re).const_mul 2).congr ?_
    filter_upwards [physicalKSHeightSlope_eq_twice_global_ae φ hφ ht] with y hy
    let u := h1D1 (globalHeightTimeExtend φ hφ t)
    change U y = 2*(u y).re ∧ (u y).im = 0 at hy
    change 2*(ψ y*u y).re = f n y
    rw [Complex.mul_re,hy.2,mul_zero,sub_zero]
    change 2*((centeredLinearizedHeightKernel (schwartzDerivative n ρ) x y).re*(u y).re) = _
    rw [centeredLinearizedHeightKernel_apply,schwartzDerivative_coe]
    dsimp [f]
    rw [hy.1]
    ring
  have hx (n : ℕ) (hn : 1≤n) : |∫ y, f n y| ≤
      M*(|r|⁻¹)^n*(∫ u, |(schwartzDerivative n unitFlankKernel u).re|) := by
    have h := reverse_joint_centered_sample φ hφ r hr ht n hn x M speed mp hU
    rw [(physicalKSFlankSample_spatial_jets φ hφ ρ
      (physicalFlankKernel_spec r hr).1 ht n).2] at h
    change |∫ y, (centeredLinearizedHeightKernel (schwartzDerivative n ρ) x y).re*U y| ≤ _ at h
    simpa only [centeredLinearizedHeightKernel_apply,schwartzDerivative_coe,f] using h
  have he : deriv (physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel ρ x)) t =
      -(∫ y, f 4 y)-(∫ y, f 2 y)-
        (∫ y, (deriv (ρ : ℝ → ℂ) (x-y)).re*(U y)^2)/2 := by
    rw [(physicalKSFlankSample_centered_time_deriv φ hφ ρ x ht).deriv]
    simp_rw [Complex.sub_re,Complex.neg_re,sub_mul,neg_mul]
    change (∫ y, -f 4 y - f 2 y) - _ = _
    have hi : Integrable (fun y => -f 4 y) := (fi 4).neg
    have H := integral_sub hi (fi 2)
    rw [show (∫ y, -f 4 y) = -(∫ y, f 4 y) from integral_neg _] at H
    exact congrArg (fun z : ℝ => z - (∫ y, (deriv (ρ : ℝ → ℂ) (x-y)).re*(U y)^2)/2) H
  let q := fun y => (deriv (ρ : ℝ → ℂ) (x-y)).re
  let Vx := fun z => physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel ρ z) t
  have space : deriv Vx x=∫ y,f 1 y := by
    have H := congrFun (physicalKSFlankSample_spatial_jets φ hφ ρ (physicalFlankKernel_spec r hr).1 ht 1).2 x
    rw [iteratedDeriv_one] at H; rw [H]
    change (∫ y,(centeredLinearizedHeightKernel (schwartzDerivative 1 ρ) x y).re*U y)=_
    simp only [centeredLinearizedHeightKernel_apply,schwartzDerivative_coe,f]
  have iq : Integrable q := ((centeredLinearizedHeightKernel (schwartzDerivative 1 ρ) x).integrable (μ:=volume)).re.congr
    (Eventually.of_forall fun y => by dsimp only [q]; rw [centeredLinearizedHeightKernel_apply,schwartzDerivative_coe,iteratedDeriv_one]; rfl)
  have zq : (∫ y,q y)=0 := by
    simpa only [q,schwartzDerivative_coe,iteratedDeriv_one] using reverse_joint_flank_jet_moment_zero ρ 1 (by decide) x
  have off (y : ℝ) (hy : r⁻¹*(x-y)∉Icc (1:ℝ) 2) : q y=0 := by
    have Z := physicalFlankKernel_jet_support r hr 1 hy
    change schwartzDerivative 1 ρ (x-y)=0 at Z
    rw [schwartzDerivative_coe,iteratedDeriv_one] at Z
    dsimp only [q]; rw [Z]; rfl
  have cU := (physicalKSHeightSlope_space_contDiff_four φ hφ ht).continuous
  have cq : Continuous q := (Complex.continuous_re.comp (ρ.smooth 1).continuous_deriv_one).comp (continuous_const.sub continuous_id)
  have bnd y : |q y*(U y-speed)^2|≤M^2* |q y| := by
    rw [abs_mul,abs_pow,mul_comm (M^2)]
    by_cases h : r⁻¹*(x-y)∈Icc (1:ℝ) 2
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hU y h) 2) (abs_nonneg _)
    · rw [off y h,abs_zero,zero_mul,zero_mul]
  have ii : Integrable (fun y => q y*(U y-speed)^2) := (iq.abs.const_mul (M^2)).mono'
    (cq.mul ((cU.sub continuous_const).pow 2)).aestronglyMeasurable
    (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using bnd y)
  have eflux : (∫ y,q y*(U y)^2)=(∫ y,q y*(U y-speed)^2)+2*speed*(∫ y,f 1 y) := by
    have ide : (fun y => q y*(U y)^2)=fun y => (q y*(U y-speed)^2+(2*speed)*(f 1 y))+q y*(-speed^2) := by
      funext y; dsimp only [q,f]; rw [iteratedDeriv_one]; ring
    have both : Integrable (fun y => q y*(U y-speed)^2+(2*speed)*(f 1 y)) := ii.add ((fi 1).const_mul (2*speed))
    rw [ide,integral_add both (iq.mul_const (-speed^2)),
      integral_add ii ((fi 1).const_mul (2*speed)),integral_const_mul,integral_mul_const,zq,zero_mul,add_zero]
  have qcap : |∫ y,q y*(U y-speed)^2|≤M^2* |r|⁻¹*(∫ y,|(schwartzDerivative 1 unitFlankKernel y).re|) := by
    have Q := reverse_joint_flank_paired_bound r hr 1 x (M^2) (fun y => (U y-speed)^2) (fun y hy => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hU y hy) 2)
    simpa only [q,schwartzDerivative_coe,iteratedDeriv_one,pow_one,ρ] using Q
  change |deriv (physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel ρ x)) t+speed*deriv Vx x|≤_
  rw [he,space]
  change |-(∫ y,f 4 y)-(∫ y,f 2 y)-(∫ y,q y*(U y)^2)/2+speed*(∫ y,f 1 y)|≤_
  rw [eflux,show -(∫ y,f 4 y)-(∫ y,f 2 y)-((∫ y,q y*(U y-speed)^2)+2*speed*(∫ y,f 1 y))/2+speed*(∫ y,f 1 y)=
      -(∫ y,f 4 y)-(∫ y,f 2 y)-(∫ y,q y*(U y-speed)^2)/2 by ring]
  have lin := abs_sub (-(∫ y,f 4 y)) (∫ y,f 2 y)
  rw [abs_neg] at lin
  have tri := abs_sub (-(∫ y,f 4 y)-(∫ y,f 2 y)) ((∫ y,q y*(U y-speed)^2)/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at tri
  linarith only [tri,lin,hx 4 (by decide),hx 2 (by decide),qcap]
end KS.Stability

