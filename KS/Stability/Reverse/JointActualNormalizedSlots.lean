import KS.Stability.Reverse.JointNormalizedFrozenSlots
import KS.Stability.PhysicalSpace.FlankReferenceFields
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- The normalized frozen coefficients belong to the same finite jet map as the
static wave; the material-pressure slot retains both occurrences of the fourth jet. -/
theorem reverse_joint_actual_normalized_slots (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (r : ℝ) (hr : 0<r) {K : ℝ} (hK : 0<K) (r₀ r₁ t x k : ℝ) (kp : 0<k) :
    let U := physicalKSHeightSlope φ hφ t
    let m := physicalTwoFlankCenter φ hφ r hr t
    let a := physicalTwoFlankAmplitude φ hφ r hr K t x
    let v := (U x-m x)/a
    let J := fun n => iteratedDeriv n U x/a
    let f := flankReferenceProfile r₀ r₁
    let X : Fin 7 → ℝ := ![v,J 1/k,J 2/k^2,J 3/k^3,J 4/k^4,a/k^3,k⁻¹^2]
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
    let wt := deriv (fun s => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s x) t
    let C := physicalFlankReferenceCoefficients φ hφ r hr K r₀ r₁ t
    let V := iteratedDeriv 4 w x+iteratedDeriv 2 w x-deriv (w*U) x-wt
    let D := -(w x+2*(iteratedDeriv 2 w x-C.spatialError x))
    let P := (V-C.pressureError x)/2
    frozenWaveSlots f X=(w x,D/k^2,P/k^4) := by
  intro U m a v J f X w wt C V D P
  let f' := fun n => iteratedDeriv n f v
  let J₂ := f' 1*J 2+f' 2*(J 1)^2
  let J₄ := f' 1*J 4+4*f' 2*J 1*J 3+3*f' 2*(J 2)^2+6*f' 3*(J 1)^2*J 2+f' 4*(J 1)^4
  let P₀ := J₄+J₂-w x*deriv U x+f' 1*(J 4+J 2)
  have sw : f v=w x := rfl
  have sp : C.spatialError x=iteratedDeriv 2 w x-J₂ := rfl
  have pr : C.pressureError x=V-P₀ := rfl
  have ap : a≠0 := (hK.trans_le (physicalTwoFlankAmplitude_ge φ hφ r hr hK t x)).ne'
  have u₁ : a*J 1=deriv U x := by change a*(iteratedDeriv 1 U x/a)=_; rw [iteratedDeriv_one]; field_simp
  have d : D= -(w x+2*J₂) := by dsimp only [D]; rw [sp]; ring
  have p : P=P₀/2 := by dsimp only [P]; rw [pr]; ring
  rw [d,p]
  let q := fun n : ℕ => J n/k^n
  have two : f' 1*q 2+f' 2*(q 1)^2=J₂/k^2 := by dsimp only [q,J₂]; field_simp
  have four : f' 1*q 4+4*f' 2*q 1*q 3+3*f' 2*(q 2)^2+6*f' 3*(q 1)^2*q 2+f' 4*(q 1)^4=J₄/k^4 := by
    dsimp only [q,J₄]; field_simp
  have first : J 1/k=q 1 := by dsimp only [q]; rw [pow_one]
  let X' : Fin 7 → ℝ := ![v,q 1,q 2,q 3,q 4,a/k^3,k⁻¹^2]
  have XX : X=X' := by dsimp only [X,X',q]; rw [pow_one]
  rw [XX]
  change (f v,-(k⁻¹^2*f v+2*(f' 1*q 2+f' 2*(q 1)^2)),
    (f' 1*q 4+4*f' 2*q 1*q 3+3*f' 2*(q 2)^2+6*f' 3*(q 1)^2*q 2+f' 4*(q 1)^4+
      k⁻¹^2*(f' 1*q 2+f' 2*(q 1)^2)-f v*(a/k^3)*q 1+f' 1*(q 4+k⁻¹^2*q 2))/2)=_
  rw [two,four,sw]
  dsimp only [P₀,q]; rw [←u₁]
  ext <;> dsimp only <;> (try field_simp)
end KS.Stability
