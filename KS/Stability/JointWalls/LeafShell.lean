import KS.Stability.JointWalls.Partition
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
namespace JointWallLeaf
variable {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {Mc Mm : ℝ} (P : JointWallLeaf φ hφ Mc Mm)
set_option maxHeartbeats 650000 in
def ShellBound (o₁ o₂ u κ k K1 K2 δ : ℝ) (x y qt : ℝ → C(ℝ,ℝ)) : Prop :=
  let T := P.duration
  let lm := movingWall P.lm P.vm
  let lc := movingWall P.lc P.vc
  let dm := movingWall P.dm P.em
  let dc := movingWall P.dc P.ec
  let A₁ := κ*(P.lm-(o₁+u*P.start)+(P.vm-u)*T.val)
  let A₂ := -κ*(P.lm-(o₂+u*P.start)+(P.vm-u)*T.val)
  let B := -κ*(P.vm-u)
  let C := κ*(P.dm+P.em*T.val)
  let D := -κ*P.em
  let age := fun r => (timeReverse T (projIcc 0 T.val T.property r)).val
  let L := fun r => normalizedAffineTilt (C+D*age r) (-(A₁+B*age r))
  let R := fun r => normalizedAffineTilt (-(C+D*age r)) (-(A₂-B*age r))
  let S := fun r => observationShellDensity lm lc dm dc P.vm P.vc P.em P.ec Mc Mm P.f P.g P.W P.V (x r) (y r) (qt r) r
  0<P.start → (∀ t∈Icc 0 T.val,0<dm t ∧ 0<dc t) →
    (∀ t∈Icc 0 T.val,Ioc (lc t) (lc t+dc t)⊆Ioc (lm t) (lm t+dm t)) →
    1≤k → 0≤K1 → 0≤K2 →
    (∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1, |x r z|≤dc r*K1) →
    (∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1, |y r z|≤(dc r)^2*K2) →
    (∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1,x r z≠0 ∨ y r z≠0 →
       let h := (lc r+dc r*z-lm r)/dm r
       δ≤L r h ∨ δ≤R r h) →
    (∀ r∈Icc 0 T.val,∀ z,qt r z=(P.vc+P.ec*z-u)/(dc r)*x r z) →
    (∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1,|physicalKSHeightSlope φ hφ (P.start+r) (lc r+dc r*z)-u|≤k^3) →
    Integrable S (timeMeasure T) →
    |∫ r,S r ∂timeMeasure T|≤(((6+k)*K1+2*K2)*Real.exp (-δ))*
      (Real.sqrt P.child*Real.sqrt (P.mother o₁ o₂ u κ k))
theorem shell_bound (o₁ o₂ u κ k K1 K2 δ : ℝ) (x y qt : ℝ → C(ℝ,ℝ)) :
    P.ShellBound o₁ o₂ u κ k K1 K2 δ x y qt := by
  unfold ShellBound
  intro T lm lc dm dc A₁ A₂ B C D age L R S hs hp hn hk h1 h2 hx hy hsep hqt hU hS
  have pm (t : TimeInterval T) : 0<affineWall T P.dm P.em t := (hp t.val t.property).1
  have Ym := reverse_physical_moving_mother_memLp P.V pm A₁ A₂ B C D k
  have H := moving_observation_shell_integral (T := T) lm lc dm dc P.vm P.vc P.em P.ec Mc Mm P.f P.g P.W P.V
    hs hp hn x y qt L R u k K1 K2 δ hk h1 h2 hx hy hsep hqt hU hS Ym
  rw [←mul_assoc]
  exact H
end JointWallLeaf
end KS.Stability