import KS.Stability.DeepWings.ActualCenteredMoment
import KS.Stability.Reverse.JointFlankMoments

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- For each true conservative sampling jet, transfer its signed velocity
moment to the short finite envelope. The cutoff faces are outside the
actual kernel support, so no artificial shell term occurs. -/
theorem PhysicalFiniteHeightLayer.wing_actual_sample_jet_moment {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {t c d m S D K r x : ℝ} (ap : 0<j.a)
    (ht : t∈Ioo j.a j.b) (cd : c≤d) (Sp : 0≤S) (Dp : 0≤D) (rp : r≠0)
    (room : Icc c d⊆Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)))
    (lip : ∀ y∈Ioo j.u j.v,∀ z∈Ioo j.u j.v,
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch t y-
        physicalKSGalileanVelocity φ hφ j.speed j.epoch t z|≤K*|y-z|)
    (support : ∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → y∈Ioo c d)
    (n : ℕ) :
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch t
    let U := physicalKSGalileanVelocity φ hφ j.speed j.epoch t
    let C := twoFootEnvelopeIn H j.age j.u j.v
    let Δ := fun y => H y-C y
    let p := deriv C
    let b := fun u : ℕ => ∫ y,|(schwartzDerivative u unitFlankKernel y).re|
    (∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → |p y-m|≤S ∧ Δ y≤D) →
    |∫ y,(schwartzDerivative n (physicalFlankKernel r rp) (x-y)).re*(U y-m)|
      ≤ S*(|r|⁻¹)^n*b n + D*(|r|⁻¹)^(n+1)*b (n+1) := by
  intro H U C Δ p b platform
  let g := fun k : ℕ => schwartzDerivative k (physicalFlankKernel r rp)
  let f := fun y : ℝ => (g n (x-y)).re
  have fC : ContDiff ℝ 1 f := Complex.reCLM.contDiff.comp
    ((g n).smooth 1 |>.comp (contDiff_const.sub contDiff_id))
  have derivF (y : ℝ) : deriv f y= -(g (n+1) (x-y)).re := by
    have hd := (((g n).smooth 1).differentiable (by decide) (x-y)).hasDerivAt
    have eq : deriv (g n : ℝ→ℂ) (x-y)=g (n+1) (x-y) := by
      dsimp only [g]
      rw [schwartzDerivative_coe,schwartzDerivative_coe,iteratedDeriv_succ]
    rw [eq] at hd
    have r := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y
      (hd.scomp y ((hasDerivAt_id y).const_sub x))
    have hr := r.deriv
    change deriv f y=Complex.reCLM ((-1 : ℝ) • g (n+1) (x-y)) at hr
    simpa only [Complex.reCLM_apply,neg_one_smul,Complex.neg_re] using hr
  have supp (k : ℕ) (y : ℝ) (hy : y∉Ioo c d) : g k (x-y)=0 :=
    physicalFlankKernel_jet_support r rp k (fun h=>hy (support y h))
  have zc : f c=0 := by rw [show f c=(g n (x-c)).re from rfl,supp n c (by simp),Complex.zero_re]
  have zd : f d=0 := by rw [show f d=(g n (x-d)).re from rfl,supp n d (by simp),Complex.zero_re]
  have H := j.wing_centered_moment ap ht cd Sp Dp room lip f fC zc zd
    (fun y _ h => (platform y (by
      by_contra q
      apply h
      change (g n (x-y)).re=0
      rw [show g n (x-y)=0 from physicalFlankKernel_jet_support r rp n q,Complex.zero_re])).1)
    (fun y _ h => (platform y (by
      by_contra q
      apply h
      rw [derivF,show g (n+1) (x-y)=0 from physicalFlankKernel_jet_support r rp (n+1) q,
        Complex.zero_re,neg_zero])).2)
  have outside {y : ℝ} (hy : y∉Ioc c d) : y∉Ioo c d := fun yh=>hy (Ioo_subset_Ioc_self yh)
  have main : (∫ y in c..d,f y*(U y-m))=∫ y,f y*(U y-m) := by
    rw [intervalIntegral.integral_of_le cd]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [show f y=(g n (x-y)).re from rfl,supp n y (outside hy),Complex.zero_re,zero_mul]
  have mass (k : ℕ) : (∫ y in c..d,|(g k (x-y)).re|)=(|r|⁻¹)^k*b k := by
    rw [intervalIntegral.integral_of_le cd,setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy=>by rw [supp k y (outside hy),Complex.zero_re,abs_zero])]
    rw [integral_sub_left_eq_self (fun y : ℝ=>|(g k y).re|) volume x]
    exact scaleFlankKernel_real_jet_L1 _ _ _ _
  change |∫ y in c..d,f y*(U y-m)|≤_ at H
  rw [main] at H
  simp_rw [derivF,abs_neg] at H
  change |∫ y,f y*(U y-m)|≤S*(∫ y in c..d,|(g n (x-y)).re|)+
    D*(∫ y in c..d,|(g (n+1) (x-y)).re|) at H
  rw [mass,mass] at H
  simpa only [mul_assoc] using H

end KS.Stability
