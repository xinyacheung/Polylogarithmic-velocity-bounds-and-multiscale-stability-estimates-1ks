import KS.Stability.PhysicalSpace.FlankLocalBounds
import KS.Stability.PhysicalSpace.FlankFourthSpatialDerivative
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- Every positive spatial derivative of a differentiated physical sample uses
only velocity relative to its Galilean frame on the actual sampling window. -/
theorem reverse_joint_centered_sample (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (r : ℝ) (hr : r≠0) {t : ℝ} (ht : 0<t) (n : ℕ) (hn : 1≤n) (x M speed : ℝ) (_mp : 0≤M)
    (cap : ∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → |physicalKSHeightSlope φ hφ t y-speed|≤M) :
    |iteratedDeriv n (fun z => physicalKSFlankSample φ hφ
      (centeredLinearizedHeightKernel (physicalFlankKernel r hr) z) t) x|≤
      M*(|r|⁻¹)^n*(∫ u,|(schwartzDerivative n unitFlankKernel u).re|) := by
  let ρ := physicalFlankKernel r hr
  let κ := schwartzDerivative n ρ
  let U := physicalKSHeightSlope φ hφ t
  let K := fun y => (κ (x-y)).re
  have intK : Integrable K := ((centeredLinearizedHeightKernel κ x).integrable (μ:=volume)).re.congr
    (Eventually.of_forall fun y => by dsimp only [K]; rw [centeredLinearizedHeightKernel_apply]; rfl)
  have zeroK : (∫ y,K y)=0 := by
    change (∫ y,(κ (x-y)).re)=_
    have Ir : (∫ y,(κ y).re)=(∫ y,κ y).re := integral_re κ.integrable
    rw [integral_sub_left_eq_self (fun u : ℝ => (κ u).re) volume x,Ir]
    suffices ∫ y,κ y = 0 by rw [this]; rfl
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    let prev := schwartzDerivative j ρ
    apply integral_eq_zero_of_hasDerivAt_of_integrable (f:=(prev : ℝ → ℂ)) _ κ.integrable prev.integrable
    intro y
    have id : κ y=deriv (prev : ℝ → ℂ) y := by
      change schwartzDerivative (j+1) ρ y=_
      rw [schwartzDerivative_coe,iteratedDeriv_succ,←schwartzDerivative_coe]
    rw [id]; exact prev.differentiableAt.hasDerivAt
  have cK : Continuous K := (Complex.continuous_re.comp κ.continuous).comp (continuous_const.sub continuous_id)
  have cU : Continuous U := (physicalKSHeightSlope_space_contDiff_four φ hφ ht).continuous
  have dom (y : ℝ) : |K y*(U y-speed)|≤M*|K y| := by
    rw [abs_mul,mul_comm M]
    by_cases h : r⁻¹*(x-y)∈Icc (1:ℝ) 2
    · exact mul_le_mul_of_nonneg_left (cap y h) (abs_nonneg _)
    · have off : κ (x-y)=0 := physicalFlankKernel_jet_support r hr n h
      simp only [K,off,Complex.zero_re,abs_zero,zero_mul,le_refl]
  have major := intK.abs.const_mul M
  have fi : Integrable (fun y => K y*(U y-speed)) := major.mono' (cK.mul (cU.sub continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using dom y)
  rw [((physicalKSFlankSample_spatial_jets φ hφ ρ (physicalFlankKernel_spec r hr).1 ht n).2)]
  change |∫ y,(centeredLinearizedHeightKernel κ x y).re*U y|≤_
  simp_rw [centeredLinearizedHeightKernel_apply]
  change |∫ y,K y*U y|≤_
  have split : (fun y => K y*U y)=(fun y => K y*(U y-speed)+K y*speed) := by funext y; ring
  rw [split,integral_add fi (intK.mul_const speed),integral_mul_const,zeroK,zero_mul,add_zero]
  calc
    _ ≤ ∫ y,M*|K y| := by
      rw [←Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le major (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using dom y)
    _ = _ := by
      rw [integral_const_mul,show (∫ y,|K y|)=(∫ y,|(κ y).re|) from integral_sub_left_eq_self (fun u : ℝ => |(κ u).re|) volume x]
      change M*(∫ y,|(schwartzDerivative n (scaleFlankKernel unitFlankKernel r hr) y).re|)=_
      rw [scaleFlankKernel_real_jet_L1,mul_assoc]
end KS.Stability
