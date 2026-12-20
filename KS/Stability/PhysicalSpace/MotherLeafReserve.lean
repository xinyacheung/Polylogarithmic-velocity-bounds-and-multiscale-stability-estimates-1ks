import KS.Stability.Reverse.MovingMotherWithEndpoint
import KS.Stability.Estimates.PiecewisePhysicalDavies
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {a l w v e M : ℝ} {g : CellL2}
  (V : ReverseClampedEvolution φ hφ a (affineWall T l v) (affineWall T w e) v e M g)
noncomputable def physicalMotherIntegral (o₁ o₂ u κ k : ℝ) : ℝ :=
  let A₁ := κ*(l-(o₁+u*a)+(v-u)*T.val)
  let A₂ := -κ*(l-(o₂+u*a)+(v-u)*T.val)
  let B := -κ*(v-u)
  let C := κ*(w+e*T.val)
  let D := -κ*e
  let θ := projIcc 0 T.val T.property
  let Z := timeReflection T.val (timeExtend V.ageCurvature)
  ∫ r,(motherJetNorm
    (normalizedAffineTilt (C+D*(timeReverse T (θ r)).val) (-(A₁+B*(timeReverse T (θ r)).val)))
    (normalizedAffineTilt (-(C+D*(timeReverse T (θ r)).val)) (-(A₂-B*(timeReverse T (θ r)).val)))
    (affineWall T w e (θ r)) k (V.physicalPath (θ r)) (cellVolterra (Z r)) (Z r))^2 ∂timeMeasure T
noncomputable def motherEndpointEnergy (L R : ℝ → ℝ) (o₁ o₂ u κ t : ℝ) (g : CellL2) : ℝ :=
  ‖wallObservation L R o₁ u κ t g‖^2+‖wallObservation L R o₂ u (-κ) t g‖^2
private theorem reverse_at_left (L R : ℝ → ℝ) (hl : L a=l) (hr : R a-L a=w) (o u κ : ℝ) :
    reverseAffineTiltState V (κ*(l-(o+u*a)+(v-u)*T.val)) (-κ*(v-u)) (κ*(w+e*T.val)) (-κ*e) T.val=
      wallObservation L R o u κ a (V.physicalPath (initialTime T)) := by
  let t := terminalTime T
  have he : projIcc 0 T.val T.property T.val=t := projIcc_of_mem T.property ⟨T.property,le_rfl⟩
  have ht : timeReverse T (initialTime T)=t := Subtype.ext (sub_zero _)
  have H := (reverse_affine_tilt_factor V (κ*(l-(o+u*a)+(v-u)*T.val)) (-κ*(v-u)) (κ*(w+e*T.val)) (-κ*e) T.val).1
  change reverseAffineTiltState V _ _ _ _ _=Real.exp (_+_*(projIcc 0 T.val T.property T.val).val) • cellExp (_+_*(projIcc 0 T.val T.property T.val).val) (V.agePath (projIcc 0 T.val T.property T.val)) at H
  rw [he] at H
  rw [H]
  unfold wallObservation ReverseClampedEvolution.physicalPath
  rw [ht,hr,hl]
  change Real.exp (κ*(l-(o+u*a)+(v-u)*T.val)+ -κ*(v-u)*T.val) •
    cellExp (κ*(w+e*T.val)+ -κ*e*T.val) (V.agePath t)=_
  rw [show κ*(l-(o+u*a)+(v-u)*T.val)+ -κ*(v-u)*T.val=κ*(l-o-u*a) by ring,
      show κ*(w+e*T.val)+ -κ*e*T.val=κ*w by ring]
theorem physical_mother_leaf_reserve (L R : ℝ → ℝ) (ha : 0<a)
    (hl : L a=l) (hr : R a-L a=w) (hl' : L (a+T.val)=l+v*T.val) (hr' : R (a+T.val)-L (a+T.val)=w+e*T.val)
    (hd : ∀ t,0<affineWall T w e t) (o₁ o₂ u κ k : ℝ) (hk : 1≤k) (hκ : |κ|≤k)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1, |physicalKSHeightSlope φ hφ (a+t.val)
      (affineWall T l v t+affineWall T w e t*y.val)-u|≤k^3) :
    motherEndpointEnergy L R o₁ o₂ u κ a (V.physicalPath (initialTime T))+
      physicalMotherIntegral V o₁ o₂ u κ k/78≤
    motherEndpointEnergy L R o₁ o₂ u κ (a+T.val) g*Real.exp (129*k^4*T.val) := by
  have H := reverse_moving_mother_physical_with_endpoint V ha hd (o₁+u*a) (o₂+u*a) u κ k hk hκ hU
  have left₁ := reverse_at_left V L R hl hr o₁ u κ
  have left₂ := reverse_at_left V L R hl hr o₂ u (-κ)
  simp only [neg_neg,neg_mul] at left₂
  have right (o h : ℝ) : wallObservation L R o u h (a+T.val) g=
      Real.exp (h*(l-(o+u*a)+(v-u)*T.val)) • cellExp (h*(w+e*T.val)) g := by
    unfold wallObservation
    rw [hr',hl']; congr 2; ring
  unfold motherEndpointEnergy
  rw [←left₁,←left₂,right,right]
  convert H using 1 <;> simp only [neg_mul,neg_neg,physicalMotherIntegral]
end KS.Stability