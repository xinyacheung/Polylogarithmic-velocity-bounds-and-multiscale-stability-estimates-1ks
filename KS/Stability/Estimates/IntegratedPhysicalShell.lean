import KS.Stability.Estimates.MixedPhysicalShellEndpoints
import KS.Stability.Estimates.ShellTimeJets
import KS.Stability.Estimates.ShellTimeCauchy
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
set_option maxHeartbeats 650000 in
theorem integrated_physical_shell (lm lc : C(ℝ,ℝ)) (m d vm vc Mc Mm : ℝ)
    (hd : 0<d) (hm : 0<m) (hs : 0<s) (f g : CellL2) :
    let dc := ContinuousMap.const ℝ d
    let dm := ContinuousMap.const ℝ m
    ∀ (W : ClampedEvolution (T := T) φ hφ s (wallTimeCoeffs lc) (wallTimeCoeffs dc) vc 0 Mc f)
      (V : ReverseClampedEvolution (T := T) φ hφ s (wallTimeCoeffs lm) (wallTimeCoeffs dm) vm 0 Mm g)
      (hn : ∀ t ∈ Icc 0 T.val,Ioc (lc t) (lc t+d) ⊆ Ioc (lm t) (lm t+m))
      (_hw : ∀ t ∈ Ioo 0 T.val,HasDerivAt lm vm t ∧ HasDerivAt lc vc t)
      (q x y L R : C(ℝ,ℝ)) (_hq : ∀ z,HasDerivAt q (x z) z) (_hx : ∀ z,HasDerivAt x (y z) z)
      (_hqz : ∀ t ∈ Icc 0 T.val,MixedWallSupport (lc t) d (lm t) m q)
      (_hxz : ∀ t ∈ Icc 0 T.val,MixedWallSupport (lc t) d (lm t) m x)
      (_hyz : ∀ t ∈ Icc 0 T.val,MixedWallSupport (lc t) d (lm t) m y)
      (k K1 K2 δ : ℝ) (_hk : 1≤k) (_h1 : 0≤K1) (_h2 : 0≤K2)
      (_hX : ∀ z ∈ Icc (0:ℝ) 1, |x z|≤d*K1) (_hY : ∀ z ∈ Icc (0:ℝ) 1, |y z|≤d^2*K2)
      (_hsep : ∀ r ∈ Icc 0 T.val,∀ z ∈ Icc (0:ℝ) 1,x z≠0 ∨ y z≠0 →
        let u := (lc r+d*z-lm r)/m
        δ≤L u ∨ δ≤R u)
      (_hU : ∀ r ∈ Icc 0 T.val,∀ z ∈ Icc (0:ℝ) 1, |physicalKSHeightSlope φ hφ (s+r) (lc r+d*z)-vc|≤k^3),
    let D := fixedNestedFamily lm lc dm dc (fun _ _ => ⟨hm,hd⟩) hn
    let θ := projIcc 0 T.val T.property
    let Z := timeReflection T.val (timeExtend V.ageCurvature)
    let X := fun r => childJetNorm d (W.path (θ r)) (cellVolterra (W.curvature r)) (W.curvature r)
    let Y := fun r => motherJetNorm L R m k (V.physicalPath (θ r)) (cellVolterra (Z r)) (Z r)
    |inner ℝ (D.forward ⟨T.val,T.property,le_rfl⟩ (cellMulC q (W.path ⟨T.val,T.property,le_rfl⟩))) g -
      inner ℝ (D.forward ⟨0,le_rfl,T.property⟩ (cellMulC q f)) (V.physicalPath ⟨0,le_rfl,T.property⟩)| ≤
      (((6+k)*K1+2*K2)*Real.exp (-δ))*Real.sqrt (∫ r,(X r)^2 ∂timeMeasure T)*
        Real.sqrt (∫ r,(Y r)^2 ∂timeMeasure T) := by
  intro dc dm W V hn hw q x y L R hq hx hqz hxz hyz k K1 K2 δ hk h1 h2 hX hY hsep hU D θ Z X Y
  let S := actualNestedShellDensity lm lc dm dc vm vc 0 0 Mc Mm f g W V x y
  have H := mixed_physical_shell_endpoints lm lc dm dc vm vc 0 0 Mc Mm f g W V hs
    (fun _ _ => ⟨hm,hd⟩) hn (fun t ht => ⟨(hw t ht).1,(hw t ht).2,hasDerivAt_const _ _,hasDerivAt_const _ _⟩)
    q x y hq hx hqz hxz hyz
  rw [H.2,intervalIntegral.integral_of_le T.property]
  have Xm := child_jet_norm_memLp d _ _ _ (actual_clamped_path_memLp W)
    (time_volterra_memLp _ (Lp.memLp W.curvature)) (Lp.memLp W.curvature)
  have Zm := reverse_physical_curvature_memLp V
  have Ym := mother_jet_norm_memLp L R m k _ _ _ (reverse_physical_path_memLp V) (time_volterra_memLp _ Zm) Zm
  have xn (r : ℝ) : 0≤X r := by dsimp [X,childJetNorm]; positivity
  have yn (r : ℝ) : 0≤Y r := by dsimp [Y,motherJetNorm,twoTiltNorm]; positivity
  apply shell_time_cauchy (timeMeasure T) S X Y _ (by positivity) H.1 Xm Ym
    (Eventually.of_forall xn) (Eventually.of_forall yn)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := T.val))] with r hr
  have ht := mem_Icc_of_Ioc hr
  have H' := actual_davies_shell_cost lm lc dm dc vm vc 0 0 Mc Mm f g W V hs
    (fun _ _ => ⟨hm,hd⟩) hn x y L R k K1 K2 δ r hk h1 h2 ht hX hY (hsep r ht)
    (fun z hz => by simpa only [dc,ContinuousMap.const_apply,zero_mul,sub_zero] using hU r ht z hz)
  apply H'.trans_eq
  dsimp only [X,Y,θ,Z]
  simp only [dc,dm,ContinuousMap.const_apply,projIcc_of_mem T.property ht]
  ac_rfl
end KS.Stability
