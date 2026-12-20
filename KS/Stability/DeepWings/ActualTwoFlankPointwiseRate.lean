import KS.Stability.DeepWings.ActualPointwiseWingFlux
import KS.Stability.DeepWings.ActualTwoFlankParameterVariation

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- Derivatives of the physical lab marker and true Galilean platform
can be compared without charging the constant frame drift. The
assertion is on the interior a.e. set used by conservative sampling. -/
theorem actual_deep_wing_galilean_marker_relative_rate {a b p epoch : ℝ}
    (Z m : ℝ→ℝ) (K : ℝ≥0) (zL : LipschitzWith K Z)
    (bound : ∀ t∈Icc a b, |m t|≤K) :
    let z := fun t=>Z t+p*(t-epoch)
    ∀ᵐ t ∂volume.restrict (Ioc a b),t∈Ioo a b →
      |deriv z t-(m t+p)|≤2*(K:ℝ) := by
  intro z
  have ae : ∀ᵐ t : ℝ,DifferentiableAt ℝ Z t := by
    have H := (zL.lipschitzOnWith (s:=univ)).ae_differentiableWithinAt_of_mem_real
    exact H.mono (fun _ hx=>(hx (mem_univ _)).differentiableAt univ_mem)
  filter_upwards [ae_restrict_of_ae ae] with t td ht
  have A := (td.hasDerivAt.fun_add (((hasDerivAt_id t).sub_const epoch).const_mul p)).deriv
  simp only [mul_one,id_eq] at A
  change deriv z t=deriv Z t+p at A
  rw [A,add_sub_add_right_eq_sub]
  have C := norm_deriv_le_of_lipschitz (x₀:=t) zL
  rw [Real.norm_eq_abs] at C
  exact (abs_sub _ _).trans (by linarith only [C,bound t (Ioo_subset_Icc_self ht)])

/-- The two true macro flank derivative prices combine at the same
time. This retains the separate local variance terms before
multiplication by the actual relative L¹ in the shape balance. -/
theorem actual_deep_wing_two_flank_parameter_flux_ae (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {a b l u r : ℝ} (rp : 0<r)
    (ap : 0<a) (ab : a≤b) (lu : l≤u) (z : ℝ→ℝ) (K : ℝ≥0)
    (zL : LipschitzOnWith K z (Icc a b)) (zr : MapsTo z (Icc a b) (Icc l u))
    (pL pR : ℝ→ℝ) :
    let A := fun r (hr : r≠0) t=>physicalKSFlankSample φ hφ
      (centeredLinearizedHeightKernel (physicalFlankKernel r hr) (z t)) t
    let m := fun t=>physicalTwoFlankCenter φ hφ r rp t (z t)
    let h := fun t=>physicalTwoFlankHalfJump φ hφ r rp t (z t)
    (∀ᵐ t ∂volume.restrict (Ioc a b),t∈Ioo a b →
      |deriv (A r rp.ne') t|≤pL t ∧ |deriv (A (-r) (neg_ne_zero.mpr rp.ne')) t|≤pR t) →
    ∀ᵐ t ∂volume.restrict (Ioc a b),t∈Ioo a b →
      |deriv m t|+|deriv h t|≤pL t+pR t := by
  intro A m h pays
  let L := A r rp.ne'
  let R := A (-r) (neg_ne_zero.mpr rp.ne')
  have lAC : AbsolutelyContinuousOnInterval L a b :=
    actual_deep_wing_sample_path_ac φ hφ r rp.ne' ap ab lu z K zL zr
  have rAC : AbsolutelyContinuousOnInterval R a b :=
    actual_deep_wing_sample_path_ac φ hφ (-r) (neg_ne_zero.mpr rp.ne') ap ab lu z K zL zr
  filter_upwards [ae_restrict_of_ae lAC.ae_differentiableAt,
    ae_restrict_of_ae rAC.ae_differentiableAt,pays] with t hl hr hpay ht
  have hu : t∈uIcc a b := by rw [uIcc_of_le ab]; exact Ioo_subset_Icc_self ht
  have dl := (hl hu).hasDerivAt
  have dr := (hr hu).hasDerivAt
  have h₁ := ((dl.fun_add dr).div_const 2).deriv
  have h₂ := ((dl.fun_sub dr).div_const 2).deriv
  change deriv m t=(deriv L t+deriv R t)/2 at h₁
  change deriv h t=(deriv L t-deriv R t)/2 at h₂
  rw [h₁,h₂,abs_div,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have Pl : |deriv L t|≤pL t := (hpay ht).1
  have Pr : |deriv R t|≤pR t := (hpay ht).2
  linarith only [abs_add_le (deriv L t) (deriv R t),abs_sub (deriv L t) (deriv R t),Pl,Pr]

end KS.Stability
