import KS.Stability.Reverse.JointPureFluxIntegrable
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- The signed small-age part of the actual adjoint form is compared
with the frozen reference on one whole clamped receiving cell. The
conjugated trajectory needs only its H² regularity; no flux is erased
at an internal reference-core endpoint. -/
theorem reverse_joint_pure_reference_defect
    (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (r : ℝ) (hr : 0<r) {K r₀ r₁ : ℝ} (hK : 0<K)
    (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hPos : 0<1-3*r₁^4/20)
    {t : ℝ} (ht : 0<t) (l u : ℝ) (lu : l≤u) (Y : ℝ → ℝ)
    (hY : ContDiff ℝ 1 Y) (hDa : AbsolutelyContinuousOnInterval (deriv Y) l u)
    (hD : ∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv Y) x) (hQ : MemLp (deriv (deriv Y)) 2 volume)
    (yl : Y l=0) (yu : Y u=0) (dl : deriv Y l=0) (du : deriv Y u=0) :
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
    let U := physicalKSHeightSlope φ hφ t
    let wt := fun x => deriv (fun s => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s x) t
    let b := fun x => -(Real.log (w x))/2
    let a := deriv b
    let F := fun x => Real.exp (b x)*Y x
    let m := fun x => deriv U x/2+(wt x+U x*deriv w x)/(2*w x)
    let Pure := fun x => -(deriv (deriv Y) x+(a x)^2*Y x)^2+
      (2*a x*deriv Y x+deriv a x*Y x)^2+(deriv Y x)^2-(a x*Y x)^2+m x*(Y x)^2
    let C := physicalFlankReferenceCoefficients φ hφ r hr K r₀ r₁ t
    let V := fun x => iteratedDeriv 4 w x+iteratedDeriv 2 w x-deriv (w*U) x-wt x
    let R := fun x => 2*C.spatialError x*(deriv F x)^2-C.pressureError x*(F x)^2/2
    let Ref := fun x => -w x*(deriv (deriv F) x)^2+
      (w x+2*iteratedDeriv 2 w x)*(deriv F x)^2-V x*(F x)^2/2-R x
    (∫ x in l..u,Pure x)-(∫ x in l..u,Ref x)=∫ x in l..u,R x := by
  intro w U wt b a F m Pure C V R Ref
  have pos (x : ℝ) : 0<w x := by
    have H := physicalTwoFlankWeight_bounds φ hφ r hr K h₀ h₁ hPos t x
    exact H.1.trans_le H.2.1
  have cw : ContDiff ℝ 2 w := (physicalTwoFlankWeight_space_contDiff φ hφ r hr hK r₀ r₁ ht).of_le (by decide)
  have cb : ContDiff ℝ 2 b := ((cw.log (fun x => (pos x).ne')).neg).div_const 2
  obtain ⟨cf,af,ad,id,iq,v₀,v₁⟩ := reverse_joint_pure_test_regularity b Y l u lu cb hY hDa hD hQ
  have iG := reverse_joint_pure_flux_integrable φ hφ r hr hK r₀ r₁ ht l u lu F cf id iq
  have E := actual_receiving_pure_flank_reference_defect φ hφ r hr hK h₀ h₁ hPos ht l u lu F cf af ad
    (v₀ l yl) (v₀ u yu) (v₁ l yl dl) (v₁ u yu du) iG
  let m₀ := fun x => deriv U x/2+
    (deriv (fun s => Real.log (physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s x)) t+
        U x*deriv (fun y => Real.log (w y)) x)/2
  have mEq : m=m₀ := by
    funext x
    have Dt := ((physicalTwoFlankWeight_time_differentiable_actual φ hφ r hr hK r₀ r₁ ht x).hasDerivAt.log (pos x).ne').deriv
    have Dx := (((cw.differentiable (by decide) x).hasDerivAt).log (pos x).ne').deriv
    change _=deriv U x/2+(_+U x*_)/2
    rw [Dt,Dx]
    dsimp only [m,wt,w]
    ring
  have J := reverse_joint_pure_weak_jet b Y m cb (hY.differentiable (by decide)) hD
  have eq : (∫ x in l..u,Pure x)=∫ x in l..u,linearizedHeightWeakJetDensity
      (b x) (a x) (deriv a x) (m₀ x) (F x) (deriv F x) (deriv (deriv F) x) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [J] with x hx
    intro _
    simpa only [←mEq] using hx
  rw [eq]
  exact E

end KS.Stability

