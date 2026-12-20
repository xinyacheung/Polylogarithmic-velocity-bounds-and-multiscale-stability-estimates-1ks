import KS.Stability.Reverse.ActualPhysicalSpatialSquares
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Q1 signed density, with the original slope and small-age material
source combined in the scalar coefficient q. -/
noncomputable def jointSpatialDensity (C H q Y D Z : ℝ) : ℝ :=
  -(Z+C^2*Y)^2+(2*C*D+H*Y)^2+D^2-(C*Y)^2+q*Y^2/2

/-- Exact Q2 identity before integration, including the fourth-order
cross term and both positive localization terms. -/
theorem reverse_joint_ims_squares {ι : Type*} (I : Finset ι) (c d h : ι → ℝ)
    (norm : ∑ i∈I,(c i)^2=1) (first : ∑ i∈I,c i*d i=0)
    (second : ∑ i∈I,c i*h i= -(∑ i∈I,(d i)^2))
    (C H q Y D Z : ℝ) :
    let p₂ := ∑ i∈I,(d i)^2
    (∑ i∈I,jointSpatialDensity C H q (c i*Y) (c i*D+d i*Y)
      (c i*Z+2*d i*D+h i*Y))=
      jointSpatialDensity C H q Y D Z-(∑ i∈I,(2*d i*D+h i*Y)^2)+
        2*p₂*(Z+C^2*Y)*Y+4*C^2*p₂*Y^2+p₂*Y^2 := by
  intro p₂
  let L := jointSpatialDensity C H q Y D Z
  let e := -4*(Z+C^2*Y)*D+4*C*Y*(2*C*D+H*Y)+2*D*Y
  let f := -2*(Z+C^2*Y)*Y
  let g := 4*C^2*Y^2+Y^2
  have row (i : ι) : jointSpatialDensity C H q (c i*Y) (c i*D+d i*Y) (c i*Z+2*d i*D+h i*Y)=
    (c i)^2*L+(c i*d i)*e+(c i*h i)*f+(d i)^2*g-(2*d i*D+h i*Y)^2 := by
    dsimp only [L,e,f,g,jointSpatialDensity]
    ring
  simp_rw [row]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,norm,first,second,zero_mul,one_mul]
  dsimp only [L,f,g,p₂]
  ring
end KS.Stability
