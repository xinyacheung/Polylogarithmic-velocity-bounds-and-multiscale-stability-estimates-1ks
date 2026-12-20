import KS.Stability.JointWalls.FixedLayerGeometry
import KS.Stability.PhysicalSpace.ActualFiniteDeepColumnVolume
import KS.Stability.DeepWings.DeepProtectedWindowScale
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- A genuinely deep terminal point in the actual fixed ancestor rectangle
pays the earlier column at the natural damping rate for every real density.
The time subwindow may be cut arbitrarily; its returned geometry is evaluated
on the same ancestor used at the adjoining root windows. -/
theorem joint_wall_fixed_deep_window :
    ∃ B : ℝ,1≤B ∧ ∀ {φ : H1} {hφ} (j : PhysicalFiniteHeightLayer φ hφ)
      (a b c d X₀ r R κ α : ℝ) (ab : a≤b) (ja : j.a≤a) (jb : b≤j.b) (rp : 0<r) (r1 : r^2≤1)
      (early : 0<a-4*r^4),
    let V := (r^3)⁻¹
    let C := 2*B+1/2
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
    let X := j.age*V^(2-κ)
    j.θ=V^(-2/3-α) → X₀∈Icc (j.u+4*j.age*V) (j.v-4*j.age*V) →
    Icc c d ⊆ Icc (j.u+4*j.age*V) (j.v-4*j.age*V) →
    (∀ x∈Icc c d,|x-X₀|≤R) →
    (∀ s∈Icc (a-4*r^4) b,∀ z∈Icc (j.u-8*r) (j.v+8*r),|physicalKSGalileanVelocity φ hφ j.speed j.epoch s z|≤V) →
    X≤H b X₀-twoFootEnvelopeIn (H b) j.age j.u j.v X₀ →
    b-a≤j.age*V^(-κ)/(8*C) → R≤j.age*V^(1-κ)/8 →
    ∀ Y : ℝ×ℝ → ℝ,IntegrableOn (fun z=>(Y z)^2) (Icc a b ×ˢ Icc c d) →
      (V^(4/3-α-2*κ)/64)*(∫ z in Icc a b ×ˢ Icc c d,(Y z)^2) ≤
      ∫ z in Icc a b ×ˢ Icc c d,j.θ/2*j.observedGeometry 0 0 z.1 (z.2+j.speed*(z.1-j.epoch))*(Y z)^2 := by
  obtain ⟨B,hB,price⟩ := physicalKS_finite_deep_column_volume_of_protected_amplitude
  refine ⟨B,hB,?_⟩
  intro φ hφ j a b c d X₀ r R κ α ab ja jb rp r1 early V C H X θ posX interior reach slope deep time side Y iY
  have vp : 0<V := inv_pos.mpr (pow_pos rp _)
  have cp : 0<C := by dsimp only [C];linarith only [hB]
  have xpositive : 0<X := mul_pos j.hAge (Real.rpow_pos_of_pos vp _)
  have θpos : 0≤j.θ := θ ▸ Real.rpow_nonneg vp.le _
  have bill := deep_protected_window_freezing_cost j.hAge vp cp (sub_nonneg.mpr ab)
    (protected_height_time_cost rp r1 (zero_le_one.trans hB)) time side
  have bound := price φ hφ j.speed j.epoch (c:=c) (d:=d) ab j.huv j.hAge rp r1 early xpositive θpos
    posX interior reach slope deep bill Y iY
  have coeff := deepColumn_geometric_rate (κ:=κ) (a:=α) j.hAge vp (le_refl ((X/2)^2/(8*j.age^2*V^2)))
  rw [←θ] at coeff
  apply (mul_le_mul_of_nonneg_right coeff (integral_nonneg (fun _=>sq_nonneg _))).trans
  apply bound.trans_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure (ℝ×ℝ))) (measurableSet_Icc.prod measurableSet_Icc)] with z hz
  have te : z.1∈Icc j.a j.b := ⟨ja.trans hz.1.1,hz.1.2.trans jb⟩
  have agree := joint_wall_fixed_layer_geometry H ab j.hab j.huv j.age z.1 z.2 hz.1 te
  have shift : z.2+j.speed*(z.1-j.epoch)+0*(z.1-0)-j.speed*(z.1-j.epoch)=z.2 := by ring
  change j.θ/2*finiteClippedEnvelopeGeometry H ab j.huv j.age (z.1,z.2)*(Y z)^2=
    j.θ/2*finiteClippedEnvelopeGeometry H j.hab j.huv j.age (z.1,z.2+j.speed*(z.1-j.epoch)+0*(z.1-0)-j.speed*(z.1-j.epoch))*(Y z)^2
  rw [shift,agree]
end KS.Stability