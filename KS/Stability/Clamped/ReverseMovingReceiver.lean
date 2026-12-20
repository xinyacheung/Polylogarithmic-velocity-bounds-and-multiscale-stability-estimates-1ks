import KS.Stability.Clamped.ReverseMovingMotherPhysical
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
  {s left width v e M : ℝ} {f : CellL2}
  (W : ReverseClampedEvolution φ hφ s (affineWall T left v)
    (affineWall T width e) v e M f)

/-- Full physical-time estimate for the actual receiver datum, with both
tilts normalized at the terminal reference receiver. No offset or width
factor is paid outside the true graph; the total constant is 156. -/
theorem reverse_moving_receiver_jet (hs : 0<s)
    (hd : ∀ t,0<affineWall T width e t) (lo hi u κ k : ℝ)
    (hκ₀ : 0≤κ) (hk : 1≤k) (hκ : |κ|≤k)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1, |physicalKSHeightSlope φ hφ (s+t.val)
      (affineWall T left v t+affineWall T width e t*y.val)-u|≤k^3)
    (Dwall : NestedWallFamily T) (I : Set ℝ) (g : CellL2)
    (hf : f=Dwall.forward ⟨T.val,⟨T.property,le_rfl⟩⟩ g)
    (hsupp : ∀ᵐ z ∂cellMeasure,z∉I → g z=0)
    (hcap : ∀ z∈I,
      let t : TimeInterval T := ⟨T.val,⟨T.property,le_rfl⟩⟩
      lo≤(Dwall.childLeft t+Dwall.childWidth t*z-Dwall.motherLeft t)/Dwall.motherWidth t ∧
      (Dwall.childLeft t+Dwall.childWidth t*z-Dwall.motherLeft t)/Dwall.motherWidth t≤hi) :
    let C := κ*(width+e*T.val)
    let B := -κ*(v-u)
    let D := -κ*e
    let θ : ℝ → TimeInterval T := projIcc 0 T.val T.property
    let Z := timeReflection T.val (timeExtend W.ageCurvature)
    let N := fun r =>
      let a := timeReverse T (θ r)
      motherJetNorm
        (normalizedAffineTilt (C+D*a.val) (-(-C*hi+B*a.val)))
        (normalizedAffineTilt (-(C+D*a.val)) (-(C*lo-B*a.val)))
        (affineWall T width e (θ r)) k (W.physicalPath (θ r))
        (cellVolterra (Z r)) (Z r)
    (∫ r,N r^2 ∂timeMeasure T)≤156*‖g‖^2*Real.exp (129*k^4*T.val) := by
  intro C B D θ Z N
  let o₁ := left+(v-u)*T.val+(width+e*T.val)*hi
  let o₂ := left+(v-u)*T.val+(width+e*T.val)*lo
  have h₁ : κ*(left-o₁+(v-u)*T.val)= -C*hi := by dsimp only [o₁,C]; ring
  have h₂ : -κ*(left-o₂+(v-u)*T.val)= C*lo := by dsimp only [o₂,C]; ring
  have H := reverse_moving_mother_physical W hs hd o₁ o₂ u κ k hk hκ hU
  dsimp only at H
  rw [h₁,h₂] at H
  have hC : 0≤C := mul_nonneg hκ₀ (hd ⟨T.val,⟨T.property,le_rfl⟩⟩).le
  have HR := (receiver_two_normalized_exp Dwall ⟨T.val,⟨T.property,le_rfl⟩⟩
    C lo hi hC I g hsupp hcap).2.2
  rw [← hf] at HR
  have HR' : ‖Real.exp (-C*hi) • cellExp C f‖^2+
      ‖Real.exp (C*lo) • cellExp (-C) f‖^2≤2*‖g‖^2 := by
    simpa only [neg_mul,neg_neg] using HR
  have HB := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left HR' (show (0:ℝ)≤78 by norm_num)) (Real.exp_pos (129*k^4*T.val)).le
  exact H.trans (by nlinarith only [HB])

end KS.Stability
