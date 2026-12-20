import KS.Stability.DeepWings.ActualCenteredSampleFlux
import KS.Stability.DeepWings.ActualFiniteFlankJetMoment

open Set Filter MeasureTheory SchwartzMap
open scoped ContDiff
namespace KS.Stability

/-- The conservative flank flux can use a platform supplied by the
finite envelope. The first, second and fourth linear moments preserve
their signs. The nonlinear remainder is centered at that platform. -/
theorem actual_deep_wing_sample_flux_about_platform (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) (r : ℝ) (hr : r≠0) {t : ℝ} (tp : 0<t)
    (x speed m : ℝ) :
    let ρ := physicalFlankKernel r hr
    let U := physicalKSHeightSlope φ hφ t
    let V := fun t => physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel ρ x) t
    let Vx := fun z => physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel ρ z) t
    let k := fun j y => (schwartzDerivative j ρ (x-y)).re
    let d := fun y => U y-m
    deriv V t+speed*deriv Vx x =
      -(∫ y,k 4 y*d y)-(∫ y,k 2 y*d y)+(speed-m)*(∫ y,k 1 y*d y)-(∫ y,k 1 y*(d y)^2)/2 := by
  intro ρ U V Vx k d
  let s := V t
  let q := fun y => U y-s
  let δ := m-s
  have act := actual_deep_wing_centered_sample_flux φ hφ r hr tp x speed
  simp only [← schwartzDerivative_coe] at act
  change deriv V t+speed*deriv Vx x =
    -(∫ y,k 4 y*q y)-(∫ y,k 2 y*q y)+(speed-s)*(∫ y,k 1 y*q y)-(∫ y,k 1 y*(q y)^2)/2 at act
  have ki (n : ℕ) : Integrable (k n) := by
    refine ((centeredLinearizedHeightKernel (schwartzDerivative n ρ) x).integrable
      (μ:=volume)).re.congr (Eventually.of_forall (fun y=>?_))
    change (centeredLinearizedHeightKernel (schwartzDerivative n ρ) x y).re=k n y
    rw [centeredLinearizedHeightKernel_apply]
  have zero (n : ℕ) (np : 1≤n) : (∫ y,k n y)=0 :=
    reverse_joint_flank_jet_moment_zero ρ n np x
  have ci (n : ℕ) (f : ℝ→ℝ) (fc : Continuous f) : Integrable (fun y=>k n y*f y) := by
    refine (Continuous.mul ?_ fc).integrable_of_hasCompactSupport ?_
    · exact Complex.reCLM.continuous.comp ((schwartzDerivative n ρ).continuous.comp
        (continuous_const.sub continuous_id))
    · apply HasCompactSupport.intro (K:=Icc (x-max r (2*r)) (x-min r (2*r))) isCompact_Icc
      intro y hy
      have off : r⁻¹*(x-y)∉Icc (1:ℝ) 2 := by
        intro h
        have eq : r*(r⁻¹*(x-y))=x-y := by rw [←mul_assoc,mul_inv_cancel₀ hr,one_mul]
        rcases lt_or_gt_of_ne hr with hneg|hpos
        · apply hy
          rw [mem_Icc]
          have H1 := mul_le_mul_of_nonpos_left h.1 hneg.le
          have H2 := mul_le_mul_of_nonpos_left h.2 hneg.le
          rw [eq] at H1 H2
          constructor
          · linarith [le_max_left r (2*r)]
          · linarith [min_le_right r (2*r)]
        · apply hy
          rw [mem_Icc]
          have H1 := mul_le_mul_of_nonneg_left h.1 hpos.le
          have H2 := mul_le_mul_of_nonneg_left h.2 hpos.le
          rw [eq] at H1 H2
          constructor
          · linarith [le_max_right r (2*r)]
          · linarith [min_le_left r (2*r)]
      change (schwartzDerivative n ρ (x-y)).re*f y=0
      rw [show schwartzDerivative n ρ (x-y)=0 from physicalFlankKernel_jet_support r hr n off,
        Complex.zero_re,zero_mul]
  have Uc : Continuous U := (physicalKSHeightSlope_space_contDiff_four φ hφ tp).continuous
  have dc : Continuous d := Uc.sub continuous_const
  have shift (n : ℕ) (np : 1≤n) : (∫ y,k n y*q y)=∫ y,k n y*d y := by
    have eq (y : ℝ) : k n y*q y=k n y*d y+δ*k n y := by dsimp only [q,d,δ]; ring
    simp_rw [eq]
    rw [integral_add (ci n d dc) ((ki n).const_mul δ),integral_const_mul,
      zero n np,mul_zero,add_zero]
  have square : (∫ y,k 1 y*(q y)^2)=(∫ y,k 1 y*(d y)^2)+2*δ*(∫ y,k 1 y*d y) := by
    have eq : (fun y=>k 1 y*(q y)^2)=
        (fun y=>k 1 y*(d y)^2+2*δ*(k 1 y*d y)+δ^2*k 1 y) := by
      funext y
      dsimp only [q,d,δ]
      ring
    rw [eq]
    have first : Integrable (fun y=>k 1 y*(d y)^2) := ci 1 (fun y => (d y)^2) (dc.pow 2)
    have middle := (ci 1 d dc).const_mul (2*δ)
    have outer := (ki 1).const_mul (δ^2)
    have h₁ := integral_add (first.add middle) outer
    have h₂ := integral_add first middle
    change (∫ y,k 1 y*(d y)^2+2*δ*(k 1 y*d y)+δ^2*k 1 y) =
      (∫ y,k 1 y*(d y)^2+2*δ*(k 1 y*d y))+(∫ y,δ^2*k 1 y) at h₁
    change (∫ y,k 1 y*(d y)^2+2*δ*(k 1 y*d y)) =
      (∫ y,k 1 y*(d y)^2)+(∫ y,2*δ*(k 1 y*d y)) at h₂
    rw [h₁,h₂,integral_const_mul,integral_const_mul,zero 1 (by decide),mul_zero,add_zero]
  rw [act,shift 4 (by decide),shift 2 (by decide),shift 1 (by decide),square]
  dsimp only [δ]
  ring

end KS.Stability
