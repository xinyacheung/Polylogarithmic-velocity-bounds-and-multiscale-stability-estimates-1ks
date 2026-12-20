import KS.Stability.Reverse.JointIMSIntegralOneSided
import KS.Stability.Reverse.JointActualCellGlobalForm
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal
namespace KS.Stability

/-- After assembly the only bad-time contribution is its localized
weighted mass on the same physical H² column. -/
theorem reverse_joint_good_bad_partition {ι : Type*} (I : Finset ι) (c d h : ι → ℝ → ℝ)
    (cd : ∀ i∈I,∀ y,HasDerivAt (c i) (d i y) y) (dh : ∀ i∈I,∀ y,HasDerivAt (d i) (h i y) y)
    (C A q Y : ℝ → ℝ) (l w s₂ s₄ ε μ : ℝ) (sp : 0≤s₂) (ep : 0<ε)
    (dy : Differentiable ℝ Y) (dz : ∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv Y) x)
    (ac : ∀ u v,AbsolutelyContinuousOnInterval Y u v) (ac' : ∀ u v,AbsolutelyContinuousOnInterval (deriv Y) u v)
    (i₀ : MemLp Y 2 volume) (i₁ : MemLp (deriv Y) 2 volume) (i₂ : MemLp (deriv (deriv Y)) 2 volume)
    (off : ∀ x,x∉Ioo l (l+w) → Y x=0)
    (norm : ∀ x∈Ioo l (l+w),∑ i∈I,(c i x)^2=1)
    (cap : ∀ x∈Ioo l (l+w),(∑ i∈I,(d i x)^2)≤s₂ ∧ (∑ i∈I,(h i x)^2)≤s₄)
    (cost : 2*s₄+25*s₂^2/ε+4*ε*s₂^2≤μ/2) (bad : ι → ℝ) :
    let V := fun i y => c i y*Y y
    let D := deriv Y
    let Z := deriv D
    let F := fun i x => jointSpatialDensity (C x) (A x) (q x) (V i x) (deriv (V i) x) (deriv (deriv (V i)) x)
    let L := fun x => jointSpatialDensity (C x) (A x) (q x) (Y x) (D x) (Z x)
    let J := fun i x => (deriv (deriv (V i)) x)^2
    Integrable L → (∀ i∈I,Integrable (F i)) → (∀ i∈I,Integrable (J i)) → (∀ i∈I,MemLp (V i) 2 volume) →
    (∀ i∈I,(∫ x,F i x)+(4*ε)*(∫ x,J i x)≤(-μ+bad i)*(∫ x,(V i x)^2)) →
    (∫ x,L x)+ε*(∫ x,(Z x)^2)+(μ/2)*(∫ x,(Y x)^2)≤∫ x,(∑ i∈I,bad i*(c i x)^2)*(Y x)^2 := by
  intro V D Z F L J iL iF iJ iV hits
  have H := reverse_joint_ims_integral_one_sided I c d h cd dh C A q Y l w s₂ s₄ ε sp ep dy dz ac ac' i₀ i₁ i₂
    (fun x hx => off x (fun h => hx (mem_Icc_of_Ioo h))) norm cap iL iF iJ
  let m := fun i => ∫ x,(V i x)^2
  let mass := ∫ x,(Y x)^2
  let Bad := fun x => (∑ i∈I,bad i*(c i x)^2)*(Y x)^2
  have sm : (∑ i∈I,m i)=mass := by
    dsimp only [m,mass]
    rw [←integral_finsetSum I (fun i hi => (iV i hi).integrable_sq)]
    apply integral_congr_ae (Eventually.of_forall (fun x => ?_))
    simp only [V,mul_pow,←Finset.sum_mul]
    by_cases inside : x∈Ioo l (l+w)
    · rw [norm x inside,one_mul]
    · rw [off x inside];ring
  have sb : (∑ i∈I,bad i*m i)=∫ x,Bad x := by
    simp_rw [m,←integral_const_mul]
    rw [←integral_finsetSum I (fun i hi => (iV i hi).integrable_sq.const_mul (bad i))]
    apply integral_congr_ae (Eventually.of_forall (fun x => ?_))
    dsimp only [Bad,V];simp only [mul_pow,Finset.sum_mul,mul_assoc]
  have sum := Finset.sum_le_sum hits
  change (∑ i∈I,((∫ x,F i x)+(4*ε)*(∫ x,J i x)))≤∑ i∈I,(-μ+bad i)*m i at sum
  simp only [add_mul,Finset.sum_add_distrib,←Finset.mul_sum,sm,sb] at sum
  change (∫ x,L x)+ε*(∫ x,(Z x)^2)≤(∑ i∈I,((∫ x,F i x)+(4*ε)*(∫ x,J i x)))+_ *mass at H
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at H
  change _+(μ/2)*mass≤∫ x,Bad x
  have mp : 0≤mass := integral_nonneg (fun _ => sq_nonneg _)
  linarith only [H,sum,mul_le_mul_of_nonneg_right cost mp]
end KS.Stability


