import KS.Stability.PhysicalSpace.ActualNearDaviesComparison
import KS.Stability.Estimates.MovingObservationShellIntegral
import KS.Stability.Clamped.ReverseMovingReceiver
import KS.Stability.Clamped.ReverseMovingMotherMemLp
import KS.Stability.Estimates.ShellGraphProduct
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
set_option maxHeartbeats 850000 in
/-- Actual clamped child and reverse receiver on affine moving windows:
the physical tilt is against a single observation speed u. -/
def ActualMovingShellClaim {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
    (mc cc mw cw vm vc em ec Mc Mm : ℝ) (f g : CellL2) : Prop :=
    let lm := movingWall mc vm
    let lc := movingWall cc vc
    let dm := movingWall mw em
    let dc := movingWall cw ec
    ∀ (hp : ∀ t∈Icc 0 T.val,0<dm t ∧ 0<dc t)
      (hn : ∀ t∈Icc 0 T.val,Ioc (lc t) (lc t+dc t) ⊆ Ioc (lm t) (lm t+dm t)),
    let Dwall : NestedWallFamily T := fixedNestedFamily (T := T) lm lc dm dc hp hn
    let recv := Dwall.forward (terminalTime T) g
    ∀ (W : ClampedEvolution φ hφ s (affineWall T cc vc) (affineWall T cw ec) vc ec Mc f)
      (V : ReverseClampedEvolution φ hφ s (affineWall T mc vm) (affineWall T mw em) vm em Mm recv)
      (x y qt : ℝ → C(ℝ,ℝ)) (lo hi u κ k K1 K2 δ : ℝ)
      (_hk : 1≤k) (_hκ₀ : 0≤κ) (_hκ : |κ|≤k) (_h1 : 0≤K1) (_h2 : 0≤K2)
      (_hx : ∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1, |x r z|≤dc r*K1)
      (_hy : ∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1, |y r z|≤(dc r)^2*K2)
      (_hqt : ∀ r∈Icc 0 T.val,∀ z,qt r z=(vc+ec*z-u)/(dc r)*x r z)
      (_hm : ∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1,|physicalKSHeightSlope φ hφ (s+r) (lm r+dm r*z)-u|≤k^3)
      (_hc : ∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1,|physicalKSHeightSlope φ hφ (s+r) (lc r+dc r*z)-u|≤k^3)
      (I : Set ℝ) (_hsupp : ∀ᵐ z ∂cellMeasure,z∉I → g z=0)
      (_hcap : ∀ z∈I,lo≤(lc T.val+dc T.val*z-lm T.val)/dm T.val ∧ (lc T.val+dc T.val*z-lm T.val)/dm T.val≤hi),
    let C := κ*(mw+em*T.val)
    let B := -κ*(vm-u)
    let D := -κ*em
    let age := fun r => (timeReverse T (projIcc 0 T.val T.property r)).val
    let L := fun r => normalizedAffineTilt (C+D*age r) (-(-C*hi+B*age r))
    let R := fun r => normalizedAffineTilt (-(C+D*age r)) (-(C*lo-B*age r))
    let S := fun r => observationShellDensity lm lc dm dc vm vc em ec Mc Mm f recv W V (x r) (y r) (qt r) r
    (∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1,x r z≠0 ∨ y r z≠0 →
       let h := (lc r+dc r*z-lm r)/dm r
       δ≤L r h ∨ δ≤R r h) → Integrable S (timeMeasure T) →
    |∫ r,S r ∂timeMeasure T|≤78*((6+k)*K1+2*K2)*Real.exp (129*k^4*T.val-δ)*‖f‖*‖g‖

set_option maxHeartbeats 850000 in
theorem actual_moving_shell_rate {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
    (mc cc mw cw vm vc em ec Mc Mm : ℝ) (f g : CellL2) (hs : 0<s) :
    ActualMovingShellClaim (T := T) (φ := φ) (hφ := hφ) (s := s) mc cc mw cw vm vc em ec Mc Mm f g := by
  unfold ActualMovingShellClaim
  intro lm lc dm dc hp hn Dwall recv W V x y qt lo hi u κ k K1 K2 δ hk hκ₀ hκ h1 h2 hx hy hqt hm hc I hsupp hcap C B D age L R S hsep hS
  have pm (t : TimeInterval T) : 0<affineWall T mw em t := (hp t.val t.property).1
  have pc (t : TimeInterval T) : 0<affineWall T cw ec t := (hp t.val t.property).2
  have X := moving_child_jet_graph W hs pc u k hk (fun t z => hc t.val t.property z.val z.property)
  have Y := reverse_moving_receiver_jet V hs pm lo hi u κ k hκ₀ hk hκ
    (fun t z => hm t.val t.property z.val z.property) Dwall I g rfl hsupp hcap
  have Ym := reverse_physical_moving_mother_memLp V pm (-C*hi) (C*lo) B C D k
  have H := moving_observation_shell_integral lm lc dm dc vm vc em ec Mc Mm f recv W V hs hp hn
    x y qt L R u k K1 K2 δ hk h1 h2 hx hy hsep hqt hc hS Ym
  exact H.trans (shell_graph_product _ _ _ _ _ _ _ _ (norm_nonneg _) (norm_nonneg _) (by positivity) le_rfl X.2 Y)
end KS.Stability