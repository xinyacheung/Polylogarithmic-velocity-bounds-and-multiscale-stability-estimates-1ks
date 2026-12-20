import KS.Stability.Reverse.JointIMSPhysicalOneSided
import KS.Stability.Reverse.JointIMSGradientCost
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- The clamped full form is paid by the cut forms and their own true
curvatures. The localization cost uses only the cutoff derivative bounds. -/
theorem reverse_joint_ims_integral_one_sided {ι : Type*} (I : Finset ι) (c d h : ι → ℝ → ℝ)
    (cd : ∀ i∈I,∀ y,HasDerivAt (c i) (d i y) y) (dh : ∀ i∈I,∀ y,HasDerivAt (d i) (h i y) y)
    (C A q Y : ℝ → ℝ) (l w s₂ s₄ ε : ℝ) (sp : 0≤s₂) (ep : 0<ε)
    (dy : Differentiable ℝ Y) (dz : ∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv Y) x)
    (ac : ∀ u v,AbsolutelyContinuousOnInterval Y u v) (ac' : ∀ u v,AbsolutelyContinuousOnInterval (deriv Y) u v)
    (i₀ : MemLp Y 2 volume) (i₁ : MemLp (deriv Y) 2 volume) (i₂ : MemLp (deriv (deriv Y)) 2 volume)
    (off : ∀ x,x∉Icc l (l+w) → Y x=0)
    (norm : ∀ x∈Ioo l (l+w),∑ i∈I,(c i x)^2=1)
    (cap : ∀ x∈Ioo l (l+w),(∑ i∈I,(d i x)^2)≤s₂ ∧ (∑ i∈I,(h i x)^2)≤s₄) :
    let V := fun i y => c i y*Y y
    let D := deriv Y
    let Z := deriv D
    let F := fun i x => jointSpatialDensity (C x) (A x) (q x) (V i x) (deriv (V i) x) (deriv (deriv (V i)) x)
    let L := fun x => jointSpatialDensity (C x) (A x) (q x) (Y x) (D x) (Z x)
    let J := fun i x => (deriv (deriv (V i)) x)^2
    Integrable L → (∀ i∈I,Integrable (F i)) → (∀ i∈I,Integrable (J i)) →
      (∫ x,L x)+ε*(∫ x,(Z x)^2)≤(∑ i∈I,((∫ x,F i x)+(4*ε)*(∫ x,J i x)))+
        (2*s₄+25*s₂^2/ε+4*ε*s₂^2)*(∫ x,(Y x)^2) := by
  intro V D Z F L J iL iF iJ
  have H := reverse_joint_ims_physical_one_sided I c d h cd dh C A q Y l w s₂ s₄ dy dz off norm cap
  have G := reverse_joint_ims_gradient_cost Y dy dz ac ac' i₀ i₁ i₂ s₂ ε sp ep
  have iz := i₂.integrable_sq
  have id := i₁.integrable_sq
  have iy := i₀.integrable_sq
  have m : Integrable (fun x => |Z x*Y x|) := by
    have H := memLp_one_iff_integrable.mp (i₂.fun_mul (r:=1) i₀)
    simpa only [Real.norm_eq_abs] using H.norm
  let sumF := fun x => ∑ i∈I,F i x
  let sumJ := fun x => ∑ i∈I,J i x
  have isF : Integrable sumF := integrable_finsetSum I iF
  have isJ : Integrable sumJ := integrable_finsetSum I iJ
  have dI := id.const_mul (8*s₂)
  have fI := iy.const_mul (2*s₄)
  have mI := m.const_mul (2*s₂)
  have jI := isJ.const_mul 2
  have yI := iy.const_mul (2*s₂^2)
  have h := integral_mono_ae iL (((isF.add dI).add fI).add mI) (H.mono fun _ hx => hx.1)
  have t := integral_mono_ae iz (jI.add yI) (H.mono fun _ hx => hx.2)
  change (∫ x,L x)≤∫ x,sumF x+8*s₂*(D x)^2+2*s₄*(Y x)^2+2*s₂*|Z x*Y x| at h
  change (∫ x,(Z x)^2)≤∫ x,2*sumJ x+2*s₂^2*(Y x)^2 at t
  have split₂ : (∫ x,sumF x+8*s₂*(D x)^2+2*s₄*(Y x)^2+2*s₂*|Z x*Y x|)=_ := integral_add ((isF.add dI).add fI) mI
  have split₁ : (∫ x,sumF x+8*s₂*(D x)^2+2*s₄*(Y x)^2)=_ := integral_add (isF.add dI) fI
  have split₀ : (∫ x,sumF x+8*s₂*(D x)^2)=_ := integral_add isF dI
  have H' : (∫ x,L x)≤(∫ x,sumF x)+(∫ x,8*s₂*(D x)^2)+(∫ x,2*s₄*(Y x)^2)+(∫ x,2*s₂*|Z x*Y x|) := h.trans_eq (by
    calc
      _ = _ := split₂
      _ = _ := congrArg (fun v => v + _) split₁
      _ = _ := congrArg (fun v => v + _ + _) split₀)
  clear h

  rw [integral_add jI yI] at t
  simp only [integral_const_mul] at H' t
  change 8*s₂*(∫ x,(D x)^2)+2*s₂*(∫ x,|Z x*Y x|)≤ε*(∫ x,(Z x)^2)+(25*s₂^2/ε)*(∫ x,(Y x)^2) at G
  have sum₀ : (∫ x,sumF x)=∑ i∈I,∫ x,F i x := integral_finsetSum I iF
  have sum₁ : (∫ x,sumJ x)=∑ i∈I,∫ x,J i x := integral_finsetSum I iJ
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←sum₀,←sum₁]
  linarith only [H',G,mul_le_mul_of_nonneg_left t (by positivity : 0≤2*ε)]
end KS.Stability


