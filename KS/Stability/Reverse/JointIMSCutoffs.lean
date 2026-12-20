import KS.Stability.Reverse.JointIMSSquares
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

private theorem first_row {ι : Type*} (I : Finset ι) (c d : ι → ℝ → ℝ) (x : ℝ)
    (cd : ∀ i∈I,∀ y,HasDerivAt (c i) (d i y) y)
    (one : (fun y => ∑ i∈I,(c i y)^2) =ᶠ[𝓝 x] fun _ => 1) :
    (∑ i∈I,c i x*d i x)=0 := by
  have H := HasDerivAt.fun_sum (u := I) (fun i hi => (cd i hi x).pow 2)
  have D := H.deriv.symm.trans (one.deriv_eq.trans (deriv_const _ _))
  simp only [Nat.cast_ofNat,Nat.reduceSubDiff,pow_one] at D
  have row (i : ι) : 2*c i x*d i x=2*(c i x*d i x) := by ring
  simp only [row,←Finset.mul_sum] at D
  linarith

theorem reverse_joint_ims_cutoffs {ι : Type*} (I : Finset ι) (c d h : ι → ℝ → ℝ) (x : ℝ)
    (cd : ∀ i∈I,∀ y,HasDerivAt (c i) (d i y) y) (dh : ∀ i∈I,∀ y,HasDerivAt (d i) (h i y) y)
    (one : (fun y => ∑ i∈I,(c i y)^2) =ᶠ[𝓝 x] fun _ => 1) :
    (∑ i∈I,c i x*d i x)=0 ∧ (∑ i∈I,c i x*h i x)= -(∑ i∈I,(d i x)^2) := by
  have zero : (fun y => ∑ i∈I,c i y*d i y) =ᶠ[𝓝 x] fun _ => 0 :=
    (eventually_eventually_nhds.2 one).mono (fun y hy => first_row I c d y cd hy)
  have H := HasDerivAt.fun_sum (u := I) (fun i hi => (cd i hi x).mul (dh i hi x))
  have D := H.deriv.symm.trans (zero.deriv_eq.trans (deriv_const _ _))
  simp only [←sq,Finset.sum_add_distrib] at D
  exact ⟨first_row I c d x cd one,by linarith⟩
end KS.Stability
