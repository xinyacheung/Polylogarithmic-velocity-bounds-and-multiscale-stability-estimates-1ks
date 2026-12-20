import KS.Stability.Reverse.JointCoreMixedMaterial
import KS.Stability.PhysicalSpace.ActualWeakJetMaterialSplit
import KS.Stability.Reverse.ActualCellWeight
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- On each true protected matched core compare the actual full joint
density to the pure physical form. This keeps the true signed pressure,
feet, geometry and the unspent part of the one material reserve. -/
theorem reverse_joint_core_physical_price {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) {t l w : ℝ} (ht : 0<t) (hw : 0<w)
    (htI : ∀ i,t∈Icc (j i).a (j i).b) (hθ : ∀ i,0≤(j i).θ)
    (buf : ∀ i y,y∈Icc l (l+w) → y+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)))
    (b₀ m Y : ℝ → ℝ) (cb : ContDiff ℝ 2 b₀) (ε δ : ℝ) (he : 0<ε) (hd : 0<δ) :
    let a := deriv b₀
    let A := deriv (fun x => ∑ i,(j i).observe 0 0 x t)
    let S := fun x => A x+a x
    let Δ := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
    let G := fun x => ∑ i,(j i).θ/2*((j i).observedGeometry 0 0 t x)
    let feet := fun x => ∑ i,(j i).θ*(j i).observedFootError 0 0 (t,x)
    let Θ := ∑ i,(j i).θ
    let Λ := ∑ i,(j i).θ*((j i).L:ℝ)^(2/3:ℝ)
    let q := fun x => deriv (physicalKSHeightSlope φ hφ t) x
    let e := physicalKSHeightLinearTerm φ hφ t
    ∀ᵐ x ∂volume,x∈Ioo l (l+w) → ∀ cap : ℝ,(a x)^2≤cap →
      let f := Y x
      let g := deriv Y x
      let z := deriv (deriv Y) x
      jointSpatialDensity (S x) (deriv S x) (2*(physicalFiniteSignedWeakPressure j 0 0 (t,x)+m x)) f g z≤
        jointSpatialDensity (a x) (deriv a x) (q x+2*m x) f g z+
        ε*((z+(a x)^2*f)^2+(2*a x*g+deriv a x*f)^2)+
        (1+ε⁻¹)*(8*(A x)^2*g^2+2*(deriv A x)^2*f^2)+
        (((1+ε⁻¹)*(2*cap*Θ+Λ^3/2)+δ-1/4)*Δ x+Θ*cap/(4*δ)-
          Θ*e x/2+feet x/2-G x)*f^2 := by
  intro a A S Δ G feet Θ Λ q e
  obtain ⟨fb,_,_,sb,k,lk⟩ := actual_finite_ancestor_common_extension j 0 0 t l (l+w) ht
    (lt_add_of_pos_right _ hw) htI buf
  filter_upwards [lk.ae_differentiableAt_real] with x dx
  intro hx cap hc f g z
  have equ : deriv fb =ᶠ[𝓝 x] A :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) (fun y hy => sb (mem_Icc_of_Ioo hy))
  have da : DifferentiableAt ℝ A x := dx.congr_of_eventuallyEq equ.symm
  have ds : deriv S x=deriv A x+deriv a x := (da.hasDerivAt.add (cb.differentiable_deriv_two x).hasDerivAt).deriv
  have H := reverse_joint_core_mixed_material j ht htI hθ buf x (mem_Icc_of_Ioo hx)
    (a x) (deriv a x) (deriv A x) (q x+2*m x) f g z cap ε δ hc he hd
  have P := physicalFiniteSignedWeakPressure_split j 0 0 (t,x) f
  simp only [zero_mul,add_zero] at P
  change physicalFiniteSignedWeakPressure j 0 0 (t,x)*f^2=
    (q x/2-Θ*e x/2+feet x/2-G x-Δ x/4)*f^2 at P
  change jointSpatialDensity (a x+A x) (deriv a x+deriv A x) _ f g z≤
    jointSpatialDensity (a x) (deriv a x) _ f g z+ε*_+_*f^2+_*_ at H
  rw [ds]
  change jointSpatialDensity (A x+a x) _ _ f g z≤_
  rw [add_comm (A x) (a x),add_comm (deriv A x) (deriv a x)]
  unfold jointSpatialDensity at H ⊢
  linarith only [H,P]

end KS.Stability

