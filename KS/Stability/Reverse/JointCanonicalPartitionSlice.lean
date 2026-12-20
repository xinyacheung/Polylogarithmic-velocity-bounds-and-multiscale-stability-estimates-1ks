import KS.Stability.Reverse.JointCanonicalFullDensity
import KS.Stability.Reverse.JointGoodBadPartition
import KS.Stability.Reverse.JointLocalizedPureTest
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal
namespace KS.Stability

/-- Local estimates on actual cut clamped jets give the form and pressure
on the very same uncut conjugated column of the time equation. -/
theorem reverse_joint_canonical_partition_slice {n : ℕ} {φ : H1} {hφ}
    (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) {t l w : ℝ} (ht : 0<t) (hw : 0<w)
    (htI : ∀ i,t∈Icc (j i).a (j i).b) (hθ : ∀ i,0≤(j i).θ)
    (buf : ∀ i x,x∈Icc l (l+w) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)))
    (r : ℝ) (hr : 0<r) {K r₀ r₁ : ℝ} (hK : 0<K) (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hP : 0<1-3*r₁^4/20)
    {p dp z : CellL2} (jet : CellZeroTraceJet p dp z)
    {ι : Type*} (I : Finset ι) (χ : ι → ℝ → ℝ) (cχ : ∀ i∈I,ContDiff ℝ 2 (χ i)) (compact : ∀ i∈I,HasCompactSupport (χ i))
    (s₂ s₄ ε μ : ℝ) (sp : 0≤s₂) (ep : 0<ε)
    (norm : ∀ x∈Ioo l (l+w),∑ i∈I,(χ i x)^2=1)
    (cap : ∀ x∈Ioo l (l+w),(∑ i∈I,(deriv (χ i) x)^2)≤s₂ ∧ (∑ i∈I,(deriv (deriv (χ i)) x)^2)≤s₄)
    (cost : 2*s₄+25*s₂^2/ε+4*ε*s₂^2≤μ/2) (bad : ι → ℝ) :
    let g := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
    let b := fun x => -(Real.log (g x))/2
    let A := fun x => deriv (fun ξ => ∑ i,(j i).observe 0 0 ξ t) x+deriv b x
    let m := fun x => (deriv (fun s => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s x) t+physicalKSHeightSlope φ hφ t x*deriv g x)/(2*g x)
    let q := fun x => physicalFiniteSignedWeakPressure j 0 0 (t,x)+m x
    let Y := fun x => Real.exp ((∑ i,(j i).observe 0 0 x t)+b x)*((Real.sqrt w)⁻¹*jetRep z ((x-l)/w))
    let Z := deriv (deriv Y)
    let B := fun x => -(Z x+(A x)^2*Y x)^2+(2*A x*deriv Y x+deriv A x*Y x)^2+(deriv Y x)^2-(A x*Y x)^2
    let Yᵢ := fun i x => χ i x*Y x
    let F := fun i x => jointSpatialDensity (A x) (deriv A x) (2*q x) (Yᵢ i x) (deriv (Yᵢ i) x) (deriv (deriv (Yᵢ i)) x)
    Integrable (fun x => (∑ i,(j i).θ/2*(j i).observedFootError 0 0 (t,x))*(Y x)^2) →
    (∀ i∈I,Integrable (F i) ∧ (∫ x,F i x)+(4*ε)*(∫ x,(deriv (deriv (Yᵢ i)) x)^2)≤(-μ+bad i)*(∫ x,(Yᵢ i x)^2)) →
    (∫ x,B x)+(∫ x,q x*(Y x)^2)+ε*(∫ x,(Z x)^2)+(μ/2)*(∫ x,(Y x)^2)≤
      ∫ x,(∑ i∈I,bad i*(χ i x)^2)*(Y x)^2 := by
  intro g b A m q Y Z B Yᵢ F fi cells
  have pos (x : ℝ) : 0<g x := by have H := physicalTwoFlankWeight_bounds φ hφ r hr K h₀ h₁ hP t x; exact H.1.trans_le H.2.1
  have cw : ContDiff ℝ 2 g := (physicalTwoFlankWeight_space_contDiff φ hφ r hr hK r₀ r₁ ht).of_le (by decide)
  have cb : ContDiff ℝ 2 b := ((cw.log (fun x => (pos x).ne')).neg).div_const 2
  have ct : Continuous (fun x => deriv (fun s => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s x) t) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have h := (physicalTwoFlankWeight_joint_time_field φ hφ r hr hK r₀ r₁ ht (le_refl t) (show x-1≤x+1 by linarith)).2
    have hm : MapsTo (fun z : ℝ => (t,z)) (Icc (x-1) (x+1)) (Icc t t ×ˢ Icc (x-1) (x+1)) := fun z hz => ⟨⟨le_rfl,le_rfl⟩,hz⟩
    exact (h.comp (continuous_const.prodMk continuous_id).continuousOn hm).continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have cm : Continuous m := (ct.add ((physicalKSHeightSlope_space_contDiff_four φ hφ ht).continuous.mul (cw.continuous_deriv (by decide)))).div
    (continuous_const.mul cw.continuous) (fun x => mul_ne_zero (by norm_num) (pos x).ne')
  obtain ⟨cy,dz,ac,i₀,i₁,i₂,wall⟩ := reverse_joint_flank_canonical_regularity j r hr hK h₀ h₁ hP jet t l w ht hw htI buf
  have off x (hx : x∉Ioo l (l+w)) : Y x=0 ∧ deriv Y x=0 := wall x (by by_contra! h; exact hx h)
  let L := fun x => jointSpatialDensity (A x) (deriv A x) (2*q x) (Y x) (deriv Y x) (Z x)
  obtain ⟨il,H⟩ := reverse_joint_canonical_full_density j ht hw htI hθ buf Y b m cy cb cm i₀ i₂ off fi
  have cuts i (hi : i∈I) := reverse_joint_localized_pure_test Y (χ i) l (l+w) cy (ac l (l+w)) dz i₀ i₁ i₂ (cχ i hi) (compact i hi)
  have N i (hi : i∈I) : MemLp (Yᵢ i) 2 volume := (cuts i hi).1.continuous.memLp_of_hasCompactSupport (compact i hi).mul_right
  have R := reverse_joint_good_bad_partition I χ (fun i => deriv (χ i)) (fun i => deriv (deriv (χ i)))
    (fun i hi x => ((cχ i hi).differentiable (by decide) x).hasDerivAt)
    (fun i hi x => ((cχ i hi).differentiable_deriv_two x).hasDerivAt)
    A (deriv A) (fun x => 2*q x) Y l w s₂ s₄ ε μ sp ep (cy.differentiable (by decide)) dz (fun _ _ => cy.contDiffOn.absolutelyContinuousOnInterval) ac i₀ i₁ i₂
    (fun x hx => (off x hx).1) norm cap cost bad il (fun i hi => (cells i hi).1) (fun i hi => (cuts i hi).2.2.2.1.integrable_sq) N (fun i hi => (cells i hi).2)
  change (∫ x,L x)=(∫ x,B x)+(∫ x,q x*(Y x)^2) at H
  rw [←H]
  exact R
end KS.Stability
