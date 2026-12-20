import KS.Stability.PhysicalSpace.ActualMixedMovingShell
import KS.Stability.Estimates.MovingNearBlockEndpoints
import KS.Stability.PhysicalSpace.ActualMovingShellRate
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
def ActualMovingEndpointClaim {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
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
      (_V : ReverseClampedEvolution φ hφ s (affineWall T mc vm) (affineWall T mw em) vm em Mm recv)
      (j dj : ℝ → Fin 3 → C(ℝ,ℝ)) (lo hi u κ k K1 K2 δ : ℝ)
      (_hk : 1≤k) (_hκ₀ : 0≤κ) (_hκ : |κ|≤k) (_h1 : 0≤K1) (_h2 : 0≤K2)
      (_hx : ∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1, |j r 1 z|≤dc r*K1)
      (_hy : ∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1, |j r 2 z|≤(dc r)^2*K2)
      (_hqt : ∀ r∈Icc 0 T.val,∀ z,dj r 0 z=(vc+ec*z-u)/(dc r)*j r 1 z)
      (_hm : ∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1,|physicalKSHeightSlope φ hφ (s+r) (lm r+dm r*z)-u|≤k^3)
      (_hc : ∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1,|physicalKSHeightSlope φ hφ (s+r) (lc r+dc r*z)-u|≤k^3)
      (I : Set ℝ) (_hsupp : ∀ᵐ z ∂cellMeasure,z∉I → g z=0)
      (_hcap : ∀ z∈I,lo≤(lc T.val+dc T.val*z-lm T.val)/dm T.val ∧ (lc T.val+dc T.val*z-lm T.val)/dm T.val≤hi)
      (_hdj : ∀ i,Continuous (fun z : ℝ × Icc (0:ℝ) 1 => dj z.1 i z.2.val))
      (_htime : ∀ t y i,HasDerivAt (fun r => j r i y) (dj t i y) t)
      (_hjet : ∀ t∈Icc 0 T.val,∀ z∈({j t,dj t} : Set (Fin 3 → C(ℝ,ℝ))),
        (∀ y,HasDerivAt (z 0) (z 1 y) y) ∧ (∀ y,HasDerivAt (z 1) (z 2 y) y))
      (_hsupport : ∀ t∈Icc 0 T.val,∀ z∈({j t,dj t} : Set (Fin 3 → C(ℝ,ℝ))),
        ∀ r∈Icc 0 T.val,∀ i,MixedWallSupport (lc r) (dc r) (lm r) (dm r) (z i)),
    let C := κ*(mw+em*T.val)
    let B := -κ*(vm-u)
    let D := -κ*em
    let age := fun r => (timeReverse T (projIcc 0 T.val T.property r)).val
    let L := fun r => normalizedAffineTilt (C+D*age r) (-(-C*hi+B*age r))
    let R := fun r => normalizedAffineTilt (-(C+D*age r)) (-(C*lo-B*age r))
    (∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1,j r 1 z≠0 ∨ j r 2 z≠0 →
       let h := (lc r+dc r*z-lm r)/dm r
       δ≤L r h ∨ δ≤R r h) →
    ∀ (Y : ClampedEvolution φ hφ s Dwall.motherLeft Dwall.motherWidth vm em Mm
      (Dwall.forward ⟨0,le_rfl,T.property⟩ f))
      (_hf : cellMulC (j 0 0) f=f) (_hg : cellMulC (j T.val 0) g=g),
    |inner ℝ (W.path (terminalTime T)) g-inner ℝ (Y.path (terminalTime T)) recv|≤78*((6+k)*K1+2*K2)*Real.exp (129*k^4*T.val-δ)*‖f‖*‖g‖

set_option maxHeartbeats 850000 in
theorem actual_moving_endpoint_rate {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
    (mc cc mw cw vm vc em ec Mc Mm : ℝ) (f g : CellL2) (hs : 0<s) :
    ActualMovingEndpointClaim (T := T) (φ := φ) (hφ := hφ) (s := s)
      mc cc mw cw vm vc em ec Mc Mm f g := by
  unfold ActualMovingEndpointClaim
  intro lm lc dm dc hp hn Dwall recv W V j dj lo hi u κ k K1 K2 δ hk hκ₀ hκ h1 h2
    hx hy hqt hm hc I hsupp hcap hdj htime hjet hsupport C B D age L R hsep Y hf hg
  let S := fun r => observationShellDensity lm lc dm dc vm vc em ec Mc Mm f recv W V (j r 1) (j r 2) (dj r 0) r
  have wall (l v t : ℝ) : HasDerivAt (movingWall l v) v t := by
    simpa [movingWall] using ((hasDerivAt_id t).const_mul v).const_add l
  obtain ⟨iS,HE⟩ := actual_mixed_moving_shell (T := T) lm lc dm dc vm vc em ec Mc Mm f recv
    W V hs hp hn (fun t _ => ⟨wall mc vm t,wall cc vc t,wall mw em t,wall cw ec t⟩)
    0 T.val le_rfl T.property le_rfl j dj hdj htime hjet hsupport
  have hiS : Integrable S (timeMeasure T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.property).mp iS
  have H := actual_moving_shell_rate (T := T) mc cc mw cw vm vc em ec Mc Mm f g hs
    hp hn W V (fun r => j r 1) (fun r => j r 2) (fun r => dj r 0)
    lo hi u κ k K1 K2 δ hk hκ₀ hκ h1 h2 hx hy hqt hm hc I hsupp hcap hsep hiS
  have he := moving_near_block_endpoints Dwall φ hφ s hs vc ec Mc vm em Mm
    (j 0 0) (j T.val 0) f g hf hg W Y V
  have h0 : projIcc 0 T.val T.property 0=(⟨0,le_rfl,T.property⟩ : TimeInterval T) :=
    projIcc_of_mem T.property ⟨le_rfl,T.property⟩
  have hT : projIcc 0 T.val T.property T.val=terminalTime T :=
    projIcc_of_mem T.property ⟨T.property,le_rfl⟩
  dsimp only at HE he H
  have hv : V.physicalPath (terminalTime T)=recv := V.physical_terminal
  erw [h0,hT,W.initial,hv,intervalIntegral.integral_of_le T.property] at HE
  have Hend : inner ℝ (W.path (terminalTime T)) g-inner ℝ (Y.path (terminalTime T)) recv=
      ∫ r,S r ∂timeMeasure T := he.trans HE
  exact (congrArg abs Hend).trans_le H
end KS.Stability

