import KS.Stability.DeepWings.ActualRelativeFlux
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Set Filter MeasureTheory SchwartzMap

namespace KS.Stability

/-- For a fixed normalized profile, varying the measured amplitude does
not require varying the shooting root. This is the time derivative with
the phase frozen at the minimizer at the testing time. -/
theorem actual_deep_wing_fixed_template_time_jet (Φ m k : ℝ→ℝ)
    {t m₁ k₁ ξ x : ℝ} (dm : HasDerivAt m m₁ t) (dk : HasDerivAt k k₁ t)
    (df : DifferentiableAt ℝ Φ (k t*(x-ξ))) :
    HasDerivAt (fun s => m s+(k s)^3*Φ (k s*(x-ξ)))
      (m₁+(3*(k t)^2*k₁)*(Φ (k t*(x-ξ))+(k t*(x-ξ))*deriv Φ (k t*(x-ξ))/3)) t := by
  have f := df.hasDerivAt.comp t (dk.mul_const (x-ξ))
  convert dm.fun_add ((dk.fun_pow 3).fun_mul f) using 1
  simp only [Function.comp_apply]
  norm_num
  ring

private theorem wing_integral_exponential_distance {γ : ℝ} (γp : 0<γ) :
    Integrable (fun y : ℝ=>Real.exp (-γ*|y|)) ∧
      (∫ y : ℝ,Real.exp (-γ*|y|))=2/γ := by
  let F := fun y : ℝ=>Real.exp (-γ*|y|)
  have Epos : EqOn F (fun y=>Real.exp (-γ*y)) (Ioi 0) := fun y hy=>by
    change 0<y at hy
    simp only [F,abs_of_pos hy]
  have Eneg : EqOn F (fun y=>Real.exp (γ*y)) (Iic 0) := fun y hy=>by
    change y≤0 at hy
    change Real.exp (-γ*|y|)=_
    rw [show -γ*|y|=γ*y by rw [abs_of_nonpos hy]; ring]
  have ipos := (integrableOn_exp_mul_Ioi (neg_neg_of_pos γp) (0:ℝ)).congr_fun Epos.symm measurableSet_Ioi
  have ineg := (integrableOn_exp_mul_Iic γp (0:ℝ)).congr_fun Eneg.symm measurableSet_Iic
  have fi : Integrable F := by
    simpa only [←compl_Iic,union_compl_self,integrableOn_univ] using ineg.union ipos
  refine ⟨fi,?_⟩
  change (∫ y,F y)=_
  rw [←integral_add_compl (s:=Iic 0) measurableSet_Iic fi,compl_Iic,
    setIntegral_congr_fun measurableSet_Iic Eneg,setIntegral_congr_fun measurableSet_Ioi Epos,
    integral_exp_mul_Iic γp,integral_exp_mul_Ioi (neg_neg_of_pos γp)]
  norm_num
  ring

/-- The stationary pure fourth-order shape incurs only the genuine
second-order defect in KS. Its total contribution to the actual
relative-energy test has size at most (2CD/γ)k⁴. -/
theorem actual_deep_wing_fixed_pure_defect (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {t l r k m ξ C D γ : ℝ}
    (tp : 0<t) (lr : l≤r) (kp : 0<k) (γp : 0<γ) (Cp : 0≤C) (Dp : 0≤D)
    (Φ χ : ℝ→ℝ) (cf : ContDiff ℝ 4 Φ) (cχ : Continuous χ)
    (ode : ∀ y,iteratedDeriv 4 Φ y+Φ y*deriv Φ y=0)
    (tail : ∀ y,|iteratedDeriv 2 Φ y|≤C*Real.exp (-γ*|y|)) :
    let U := physicalKSHeightSlope φ hφ t
    let S := fun x => m+k^3*Φ (k*(x-ξ))
    let R := fun x=> -iteratedDeriv 4 S x-iteratedDeriv 2 S x-(S x-m)*deriv S x
    (∀ x∈Icc l r,0≤χ x ∧ χ x≤1 ∧ |U x-S x|≤D) →
    (∀ x,R x= -k^5*iteratedDeriv 2 Φ (k*(x-ξ))) ∧
    |∫ x in l..r,χ x*(U x-S x)*R x|≤2*C*D*k^4/γ := by
  intro U S R cap
  have jet (n : ℕ) (nn : 0<n) (nm : n≤4) (x : ℝ) :
      iteratedDeriv n S x=k^(n+3)*iteratedDeriv n Φ (k*(x-ξ)) := by
    let f := fun y:ℝ=>Φ (k*y)
    change iteratedDeriv n (fun y=>m+k^3*f (y-ξ)) x=_
    rw [iteratedDeriv_const_add nn,iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_sub_const]
    change k^3*iteratedDeriv n (fun y=>Φ (k*y)) (x-ξ)=_
    rw [congrFun (iteratedDeriv_comp_const_mul (cf.of_le (by exact_mod_cast nm)) k) (x-ξ)]
    rw [pow_add]
    ring
  have residual (x : ℝ) : R x= -k^5*iteratedDeriv 2 Φ (k*(x-ξ)) := by
    dsimp only [R]
    have first := jet 1 (by decide) (by decide) x
    rw [iteratedDeriv_one,iteratedDeriv_one] at first
    rw [jet 4 (by decide) (by decide),jet 2 (by decide) (by decide),first]
    norm_num
    dsimp only [S]
    linear_combination -k^7*(ode (k*(x-ξ)))
  refine ⟨residual,?_⟩
  let f := fun x=>χ x*(U x-S x)*R x
  let F := fun y:ℝ=>Real.exp (-γ*|y|)
  have Fcont : Continuous F := by dsimp only [F]; fun_prop
  have scont : Continuous S := by dsimp only [S]; fun_prop
  have ucont : Continuous U := (physicalKSHeightSlope_space_contDiff_four φ hφ tp).continuous
  have rcont : Continuous R := by
    rw [funext residual]
    exact continuous_const.mul ((cf.continuous_iteratedDeriv 2 (by norm_num)).comp
      (continuous_const.mul (continuous_id.sub continuous_const)))
  have fcont : Continuous f := (cχ.mul (ucont.sub scont)).mul rcont
  have hbound : |∫ x in l..r,f x|≤(C*D*k^5)*(∫ x in l..r,F (k*(x-ξ))) := by
    apply (intervalIntegral.abs_integral_le_integral_abs lr).trans
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on lr (fcont.abs.intervalIntegrable l r)
      ((Fcont.comp (continuous_const.mul (continuous_id.sub continuous_const))).const_mul _ |>.intervalIntegrable l r)
    intro x hx
    obtain ⟨cz,co,vel⟩ := cap x hx
    have S₀ := mul_le_mul co vel (abs_nonneg _) zero_le_one
    have R₀ := mul_le_mul_of_nonneg_left (tail (k*(x-ξ))) (pow_nonneg kp.le 5)
    dsimp only [f]
    rw [abs_mul,abs_mul,abs_of_nonneg cz,residual x,abs_mul,abs_neg,abs_of_pos (pow_pos kp 5)]
    calc
      _ ≤ (1*D)*(k^5*(C*F (k*(x-ξ)))) :=
        mul_le_mul S₀ R₀ (by positivity) (by positivity)
      _ = _ := by
        change (1*D)*(k^5*(C*F (k*(x-ξ))))=(C*D*k^5)*F (k*(x-ξ))
        ring
  obtain ⟨fi,fiV⟩ := wing_integral_exponential_distance γp
  have map : (∫ x in l..r,F (k*(x-ξ))) = k⁻¹*(∫ x in k*(l-ξ)..k*(r-ξ),F x) := by
    rw [intervalIntegral.integral_comp_sub_right (f:=fun y=>F (k*y)),
      intervalIntegral.integral_comp_mul_left (f:=F) kp.ne',smul_eq_mul]
  have all : (∫ x in k*(l-ξ)..k*(r-ξ),F x)≤2/γ := by
    rw [intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left (sub_le_sub_right lr ξ) kp.le),←fiV]
    exact setIntegral_le_integral fi (Eventually.of_forall (fun _=>Real.exp_nonneg _))
  refine hbound.trans ?_
  rw [map]
  calc
    _ ≤ (C*D*k^5)*(k⁻¹*(2/γ)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left all (inv_nonneg.mpr kp.le)) (by positivity)
    _ = _ := by field_simp [kp.ne',γp.ne']

end KS.Stability
