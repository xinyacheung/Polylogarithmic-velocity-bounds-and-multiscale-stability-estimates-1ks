import KS.Stability.Reverse.JointIMSCutoffs
import KS.Stability.Reverse.PhysicalZeroJet
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Full localization of the physical signed quadratic form for an H²
test. The derivative of each cutoff is computed before taking squares. -/
theorem reverse_joint_ims_physical_jet {ι : Type*} (I : Finset ι) (c d h : ι → ℝ → ℝ)
    (cd : ∀ i∈I,∀ y,HasDerivAt (c i) (d i y) y) (dh : ∀ i∈I,∀ y,HasDerivAt (d i) (h i y) y)
    (C A q Y : ℝ → ℝ) (x : ℝ) (dy : Differentiable ℝ Y) (dz : DifferentiableAt ℝ (deriv Y) x)
    (one : (fun y => ∑ i∈I,(c i y)^2) =ᶠ[𝓝 x] fun _ => 1) :
    let V := fun i y => c i y*Y y
    let D := deriv Y x
    let Z := deriv (deriv Y) x
    let p₂ := ∑ i∈I,(d i x)^2
    (∑ i∈I,jointSpatialDensity (C x) (A x) (q x) (V i x) (deriv (V i) x) (deriv (deriv (V i)) x))=
      jointSpatialDensity (C x) (A x) (q x) (Y x) D Z-(∑ i∈I,(2*d i x*D+h i x*Y x)^2)+
        2*p₂*(Z+(C x)^2*Y x)*Y x+4*(C x)^2*p₂*(Y x)^2+p₂*(Y x)^2 := by
  intro V D Z p₂
  have first (i) (hi : i∈I) : deriv (V i) = fun y => c i y*deriv Y y+d i y*Y y := by
    funext y
    have H := ((cd i hi y).mul (dy y).hasDerivAt).deriv
    change deriv (V i) y=_ at H
    rw [H]
    ring
  have second (i) (hi : i∈I) : deriv (deriv (V i)) x=c i x*Z+2*d i x*D+h i x*Y x := by
    rw [first i hi]
    change deriv (c i*deriv Y+d i*Y) x=_
    rw [(((cd i hi x).mul dz.hasDerivAt).add ((dh i hi x).mul (dy x).hasDerivAt)).deriv]
    dsimp only [Z,D]
    ring
  obtain ⟨firstRow,secondRow⟩ := reverse_joint_ims_cutoffs I c d h x cd dh one
  apply Eq.trans _ (reverse_joint_ims_squares I (fun i => c i x) (fun i => d i x) (fun i => h i x)
    one.eq_of_nhds firstRow secondRow (C x) (A x) (q x) (Y x) D Z)
  apply Finset.sum_congr rfl
  intro i hi
  rw [second i hi,first i hi]
end KS.Stability
