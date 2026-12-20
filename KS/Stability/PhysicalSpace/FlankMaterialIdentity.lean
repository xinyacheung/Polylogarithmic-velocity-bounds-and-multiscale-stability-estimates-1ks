import KS.Stability.PhysicalSpace.SlopePDE
import KS.Stability.PhysicalSpace.FlankMaterialParameters

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- The actual material derivative of the positive two-flank weight.
The physical PDE supplies precisely the two linear KS jets. The
remaining rate contains only derivatives of the sampled parameters. -/
theorem physicalTwoFlankWeight_material_identity (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
    {K : ℝ} (hK : 0 < K) (r₀ r₁ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    let U := physicalKSHeightSlope φ hφ
    let m := physicalTwoFlankCenter φ hφ r hr
    let a := physicalTwoFlankAmplitude φ hφ r hr K
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁
    let v := (U t x-m t x)/a t x
    let mat := fun g : ℝ → ℝ → ℝ => deriv (fun τ => g τ x) t+U t x*deriv (g t) x
    mat w = -(deriv (flankReferenceProfile r₀ r₁) v)*
      (iteratedDeriv 4 (U t) x+iteratedDeriv 2 (U t) x + mat m+v*mat a)/a t x := by
  dsimp only
  let U := physicalKSHeightSlope φ hφ
  let m := physicalTwoFlankCenter φ hφ r hr
  let a := physicalTwoFlankAmplitude φ hφ r hr K
  let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁
  let g := flankReferenceProfile r₀ r₁
  let v := fun s y => (U s y-m s y)/a s y
  let l := physicalFlankKernel r hr.ne'
  let r' := physicalFlankKernel (-r) (neg_ne_zero.mpr hr.ne')
  let L := centeredLinearizedHeightKernel l x
  let R := centeredLinearizedHeightKernel r' x
  let mat := fun g : ℝ → ℝ → ℝ => deriv (fun τ => g τ x) t+U t x*deriv (g t) x
  have ha0 : a t x ≠ 0 := (lt_of_lt_of_le hK
    (physicalTwoFlankAmplitude_ge φ hφ r hr hK t x)).ne'
  obtain ⟨hm,ha,_⟩ := physicalKSFlank_parameters_time_deriv φ hφ L R K hK
    flankAmplitudeFloor (flankAmplitudeFloor_contDiff.differentiable (by simp))
    flankAmplitudeFloor_ge_one ht
  have hmₜ : DifferentiableAt ℝ (fun τ => m τ x) t := hm.differentiableAt
  have haₜ : DifferentiableAt ℝ (fun τ => a τ x) t := by
    simpa [a,physicalTwoFlankAmplitude,physicalTwoFlankHalfJump,L,R,l,r',div_div,mul_assoc]
      using ha.differentiableAt
  have hL := (physicalKSFlankSample_spatial_jets φ hφ l
    (physicalFlankKernel_spec r hr.ne').1 ht 0).1.differentiable (by simp) x
  have hR := (physicalKSFlankSample_spatial_jets φ hφ r'
    (physicalFlankKernel_spec (-r) (neg_ne_zero.mpr hr.ne')).1 ht 0).1.differentiable (by simp) x
  have hmₓ : DifferentiableAt ℝ (m t) x := (hL.add hR).div_const 2
  have haₓ : DifferentiableAt ℝ (a t) x :=
    (flankAmplitudeFloor_contDiff.differentiable (by simp) _ |>.comp x
      (((hL.sub hR).div_const 2).div_const K)).const_mul K
  have hUₜ : DifferentiableAt ℝ (fun τ => U τ x) t :=
    (hasDerivAt_physicalKSHeightSlope_PDE φ hφ ht x).differentiableAt
  have hUₓ : DifferentiableAt ℝ (U t) x := by
    have H := (globalHeightRepresentativeTime_spatial_and_timePDE φ hφ t ht).1
    have H' : ContDiff ℝ 3 (deriv (fun y => globalHeightRepresentativeTime φ hφ t y)) := H.deriv'
    change DifferentiableAt ℝ (fun y => 2*(iteratedDeriv 1 (fun z =>
      globalHeightRepresentativeTime φ hφ t z) y).re) x
    simpa only [iteratedDeriv_one] using
      (hasDerivAt_twiceRe ((H'.differentiable (by norm_num) x).hasDerivAt)).differentiableAt
  have hg := (flankReferenceProfile_contDiff r₀ r₁).differentiable (by simp) (v t x)
  have Hvₜ := (hUₜ.hasDerivAt.fun_sub hmₜ.hasDerivAt).fun_div haₜ.hasDerivAt ha0
  have Hvₓ := (hUₓ.hasDerivAt.fun_sub hmₓ.hasDerivAt).fun_div haₓ.hasDerivAt ha0
  have Hwₜ := (hg.hasDerivAt.comp t Hvₜ).deriv
  have Hwₓ := (hg.hasDerivAt.comp x Hvₓ).deriv
  change mat w = -deriv g (v t x)*
    (iteratedDeriv 4 (U t) x+iteratedDeriv 2 (U t) x+mat m+v t x*mat a)/a t x
  have ht' : deriv (fun τ => U τ x) t =
      -(iteratedDeriv 4 (U t) x)-iteratedDeriv 2 (U t) x-U t x*deriv (U t) x :=
    (hasDerivAt_physicalKSHeightSlope_PDE φ hφ ht x).deriv
  dsimp only [mat]
  change deriv (fun τ => g (v τ x)) t+U t x*deriv (fun y => g (v t y)) x = _
  rw [show deriv (fun τ => g (v τ x)) t = _ from Hwₜ,
      show deriv (fun y => g (v t y)) x = _ from Hwₓ, ht']
  dsimp only [v]
  field_simp [ha0]
  ring


end KS.Stability
