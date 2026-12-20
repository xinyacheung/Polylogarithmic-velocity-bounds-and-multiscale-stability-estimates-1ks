import KS.Stability.DeepWings.ActualPlatformFlux

open Set Filter MeasureTheory SchwartzMap
open scoped ContDiff
namespace KS.Stability

/-- On one true buffered wing, a signed change of the sampling width
uses the same finite-envelope moments. The only unsigned contribution
from the conservative flux is the true square fluctuation on the wing. -/
theorem PhysicalFiniteHeightLayer.wing_actual_sample_rate {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {t c d m S D K r x : ℝ} (ap : 0<j.a)
    (ht : t∈Ioo j.a j.b) (cd : c≤d) (Sp : 0≤S) (Dp : 0≤D) (rp : r≠0)
    (room : Icc c d⊆Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)))
    (lip : ∀ y∈Ioo j.u j.v,∀ z∈Ioo j.u j.v,
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch t y-
        physicalKSGalileanVelocity φ hφ j.speed j.epoch t z|≤K*|y-z|)
    (support : ∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → y∈Ioo c d)
    (speed B : ℝ) (_Bp : 0≤B)
    (kernel : ∀ z,|(schwartzDerivative 1 unitFlankKernel z).re|≤B) :
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch t
    let U := physicalKSGalileanVelocity φ hφ j.speed j.epoch t
    let C := twoFootEnvelopeIn H j.age j.u j.v
    let b := fun u : ℕ => ∫ y,|(schwartzDerivative u unitFlankKernel y).re|
    let J := fun n => S*(|r|⁻¹)^n*b n + D*(|r|⁻¹)^(n+1)*b (n+1)
    let o := j.speed*(t-j.epoch)
    let ρ := physicalFlankKernel r rp
    let V := fun t => physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel ρ (x+o)) t
    let Vx := fun z => physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel ρ z) t
    (∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → |deriv C y-m|≤S ∧ H y-C y≤D) →
    |deriv V t+speed*deriv Vx (x+o)|≤
      J 4+J 2+|speed-(m+j.speed)| *J 1+
        B*(|r|⁻¹)^2*(∫ y in c..d,(U y-m)^2)/2 := by
  intro H U C b J o ρ V Vx platform
  let k := fun n y => (schwartzDerivative n ρ (x-y)).re
  let f := fun y => U y-m
  have lab (y : ℝ) : physicalKSHeightSlope φ hφ t (y+o)-(m+j.speed)=f y := by
    change _ = physicalKSHeightSlope φ hφ t (y+o)-j.speed-m
    ring
  have tr (n : ℕ) (e : ℕ) :
      (∫ y,(schwartzDerivative n ρ (x+o-y)).re*
        (physicalKSHeightSlope φ hφ t y-(m+j.speed))^e)=∫ y,k n y*(f y)^e := by
    rw [←integral_add_right_eq_self (fun y => (schwartzDerivative n ρ (x+o-y)).re*
        (physicalKSHeightSlope φ hφ t y-(m+j.speed))^e) o]
    apply integral_congr_ae
    filter_upwards with y
    rw [lab]
    rw [show x+o-(y+o)=x-y by ring]
  have F := actual_deep_wing_sample_flux_about_platform φ hφ r rp (ap.trans ht.1)
    (x+o) speed (m+j.speed)
  have flux : deriv V t+speed*deriv Vx (x+o)=
      -(∫ y,k 4 y*f y)-(∫ y,k 2 y*f y)+(speed-(m+j.speed))*(∫ y,k 1 y*f y)-
      (∫ y,k 1 y*(f y)^2)/2 := by
    let kl := fun n y => (schwartzDerivative n ρ (x+o-y)).re
    let fl := fun y => physicalKSHeightSlope φ hφ t y-(m+j.speed)
    change deriv V t+speed*deriv Vx (x+o)=
      -(∫ y,kl 4 y*fl y)-(∫ y,kl 2 y*fl y)+(speed-(m+j.speed))*(∫ y,kl 1 y*fl y)-
      (∫ y,kl 1 y*(fl y)^2)/2 at F
    have tr₁ (n : ℕ) : (∫ y,kl n y*fl y)=∫ y,k n y*f y := by
      simpa only [pow_one] using tr n 1
    have tr₂ : (∫ y,kl 1 y*(fl y)^2)=∫ y,k 1 y*(f y)^2 := tr 1 2
    rw [tr₁ 4,tr₁ 2,tr₁ 1,tr₂] at F
    exact F
  have lin (n : ℕ) : |∫ y,k n y*f y|≤J n :=
    j.wing_actual_sample_jet_moment ap ht cd Sp Dp rp room lip support n platform
  have zero_out (y : ℝ) (hy : y∉Ioc c d) : k 1 y=0 := by
    change (schwartzDerivative 1 ρ (x-y)).re=0
    rw [show schwartzDerivative 1 ρ (x-y)=0 from physicalFlankKernel_jet_support r rp 1
      (fun hh=>hy (Ioo_subset_Ioc_self (support y hh))),Complex.zero_re]
  have ker (y : ℝ) : |k 1 y|≤B*(|r|⁻¹)^2 := by
    change |(schwartzDerivative 1 (scaleFlankKernel unitFlankKernel r rp) (x-y)).re|≤_
    rw [scaleFlankKernel_real_jet,abs_mul,abs_mul,pow_one,abs_inv,abs_abs,abs_inv]
    have K := mul_le_mul_of_nonneg_left (kernel (r⁻¹*(x-y))) (show 0≤|r|⁻¹*|r|⁻¹ by positivity)
    linarith only [K,show |r|⁻¹*|r|⁻¹*B=B*(|r|⁻¹)^2 by ring]
  have fc : Continuous f := by
    change Continuous (fun y=>physicalKSHeightSlope φ hφ t (y+o)-j.speed-m)
    exact (((physicalKSHeightSlope_space_contDiff_four φ hφ (ap.trans ht.1)).continuous.comp
      (continuous_id.add continuous_const)).sub continuous_const).sub continuous_const
  have kc : Continuous (k 1) := Complex.reCLM.continuous.comp
    ((schwartzDerivative 1 ρ).continuous.comp (continuous_const.sub continuous_id))
  have nonlin : |∫ y,k 1 y*(f y)^2|≤B*(|r|⁻¹)^2*(∫ y in c..d,(f y)^2) := by
    have eq : (∫ y in Ioc c d,k 1 y*(f y)^2)=∫ y,k 1 y*(f y)^2 :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy=>by rw [zero_out y hy,zero_mul])
    rw [←eq,←intervalIntegral.integral_of_le cd,←intervalIntegral.integral_const_mul]
    calc
      _ ≤ ∫ y in c..d,|k 1 y*(f y)^2| := by
        simpa only [←intervalIntegral.integral_of_le cd,Real.norm_eq_abs] using
          norm_integral_le_integral_norm (f:=fun y=>k 1 y*(f y)^2) (μ:=volume.restrict (Ioc c d))
      _ ≤ _ := intervalIntegral.integral_mono_on cd
        ((kc.mul (fc.pow 2)).abs.intervalIntegrable c d) ((fc.pow 2).const_mul _ |>.intervalIntegrable c d)
        (fun y _=>by rw [abs_mul,abs_of_nonneg (sq_nonneg (f y))]; exact
          mul_le_mul_of_nonneg_right (ker y) (sq_nonneg _))
  rw [flux]
  calc
    _ ≤ |∫ y,k 4 y*f y|+|∫ y,k 2 y*f y|+|speed-(m+j.speed)| *|∫ y,k 1 y*f y|+
        |∫ y,k 1 y*(f y)^2| /2 := by
      let A := ∫ y,k 4 y*f y
      let C := ∫ y,k 2 y*f y
      let L := (speed-(m+j.speed))*(∫ y,k 1 y*f y)
      let Q := (∫ y,k 1 y*(f y)^2)/2
      have h₁ : |-A-C|≤|-A|+|-C| := by
        simpa only [sub_eq_add_neg] using abs_add_le (-A) (-C)
      have h₂ : |-A-C+L|≤|-A|+|-C|+|L| :=
        (abs_add_le (-A-C) L).trans (add_le_add h₁ le_rfl)
      have h₃ : |(-A-C+L)-Q|≤|-A|+|-C|+|L|+|-Q| := by
        simpa only [sub_eq_add_neg] using
          (abs_add_le (-A-C+L) (-Q)).trans (add_le_add h₂ le_rfl)
      change |(-A-C+L)-Q|≤|A|+|C|+|speed-(m+j.speed)| *|∫ y,k 1 y*f y|+
        |∫ y,k 1 y*(f y)^2| /2
      simpa only [sub_eq_add_neg,abs_neg,L,Q,abs_mul,abs_div,
        abs_of_nonneg (show (0:ℝ)≤2 by norm_num)] using h₃
    _ ≤ _ := add_le_add (add_le_add (add_le_add (lin 4) (lin 2))
      (mul_le_mul_of_nonneg_left (lin 1) (abs_nonneg _))) (div_le_div_of_nonneg_right nonlin (by norm_num))

end KS.Stability

