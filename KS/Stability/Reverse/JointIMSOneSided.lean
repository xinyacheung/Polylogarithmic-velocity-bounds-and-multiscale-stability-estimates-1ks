import KS.Stability.Reverse.JointIMSPhysicalJet
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- In the direction needed to reconstruct the global upper form, the
squared gauge slope has a favorable sign. No ancestor reserve is spent. -/
theorem reverse_joint_ims_one_sided {ι : Type*} (I : Finset ι) (c d h : ι → ℝ)
    (norm : ∑ i∈I,(c i)^2=1) (first : ∑ i∈I,c i*d i=0)
    (second : ∑ i∈I,c i*h i= -(∑ i∈I,(d i)^2))
    (C A q Y D Z : ℝ) :
    let p₂ := ∑ i∈I,(d i)^2
    let p₄ := ∑ i∈I,(h i)^2
    let J := fun i => c i*Z+2*d i*D+h i*Y
    jointSpatialDensity C A q Y D Z≤
      (∑ i∈I,jointSpatialDensity C A q (c i*Y) (c i*D+d i*Y) (J i))+
      8*p₂*D^2+2*p₄*Y^2+2*p₂*|Z*Y| ∧
    Z^2≤2*(∑ i∈I,(J i)^2)+2*p₂^2*Y^2 := by
  intro p₂ p₄ J
  have ims := reverse_joint_ims_squares I c d h norm first second C A q Y D Z
  let U := ∑ i∈I,(2*d i*D+h i*Y)^2
  have up : U≤p₂*(8*D^2)+p₄*(2*Y^2) := by
    dsimp only [U,p₂,p₄];rw [Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _;nlinarith only [sq_nonneg (2*d i*D-h i*Y)]
  have pp : 0≤p₂ := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have reserve := mul_nonneg (mul_nonneg pp (sq_nonneg C)) (sq_nonneg Y)
  have py := mul_nonneg pp (sq_nonneg Y)
  constructor
  · change (∑ i∈I,jointSpatialDensity C A q (c i*Y) (c i*D+d i*Y) (J i))=
      jointSpatialDensity C A q Y D Z-U+2*p₂*(Z+C^2*Y)*Y+4*C^2*p₂*Y^2+p₂*Y^2 at ims
    linarith only [ims,up,reserve,py,mul_le_mul_of_nonneg_left (neg_le_abs (Z*Y)) pp]
  · have row (i : ι) : c i*J i=(c i)^2*Z+2*(c i*d i)*D+(c i*h i)*Y := by dsimp only [J];ring
    have eq : (∑ i∈I,c i*J i)=Z-p₂*Y := by
      simp only [row,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,norm,first,second,one_mul,mul_zero,zero_mul,add_zero,neg_mul]
      rfl
    have cs := Finset.sum_mul_sq_le_sq_mul_sq I c J
    rw [eq,norm,one_mul] at cs
    nlinarith only [cs,sq_nonneg (Z-2*p₂*Y)]
end KS.Stability
