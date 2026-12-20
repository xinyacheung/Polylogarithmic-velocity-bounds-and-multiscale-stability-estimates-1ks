import KS.Stability.JointWalls.WeightedObservationCost
import KS.Stability.Estimates.MovingChildJetGraph
import KS.Stability.Estimates.IntegratedPhysicalShell
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Cauchy--Schwarz on the actual moving nested shell, retaining the two
integrals so that adjacent leaves can be summed before paying any rates. -/
theorem joint_wall_weighted_observation_integral {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
    (lm lc dm dc : C(ℝ,ℝ)) (vm vc em ec Mc Mm : ℝ) (f g : CellL2)
    (W : ClampedEvolution (T := T) φ hφ s (wallTimeCoeffs lc) (wallTimeCoeffs dc) vc ec Mc f)
    (V : ReverseClampedEvolution (T := T) φ hφ s (wallTimeCoeffs lm) (wallTimeCoeffs dm) vm em Mm g)
    (hs : 0<s) (hp : ∀ t∈Icc 0 T.val,0<dm t ∧ 0<dc t)
    (hn : ∀ t∈Icc 0 T.val,Ioc (lc t) (lc t+dc t) ⊆ Ioc (lm t) (lm t+dm t))
    (B : ℝ → C(ℝ,ℝ)) (x y qt L R : ℝ → C(ℝ,ℝ)) (u k K1 K2 δ : ℝ) (hk : 1≤k) (h1 : 0≤K1) (h2 : 0≤K2)
    (hx : ∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1, |x r z|≤dc r*K1)
    (hy : ∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1, |y r z|≤(dc r)^2*K2)
    (hsep : ∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1,x r z≠0 ∨ y r z≠0 →
      let h := (lc r+dc r*z-lm r)/dm r
      δ≤L r h ∨ δ≤R r h)
    (hqt : ∀ r∈Icc 0 T.val,∀ z,qt r z=(vc+ec*z-u)/(dc r)*x r z)
    (hU : ∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1,|physicalKSHeightSlope φ hφ (s+r) (lc r+dc r*z)-u|≤k^3) :
    let S := fun r => observationShellDensity lm lc dm dc vm vc em ec Mc Mm f g W V (x r) (y r) (qt r) r
    let θ := projIcc 0 T.val T.property
    let Z := timeReflection T.val (timeExtend V.ageCurvature)
    let Bc := fun r => ancestorPhysical (B (s+r)) (lc r) (dc r)
    let Bm := fun r => ancestorPhysical (B (s+r)) (lm r) (dm r)
    let X := fun r => childJetNorm (dc (θ r).val) (ancestorExp (-(Bc r)) (W.path (θ r))) (ancestorExp (-(Bc r)) (cellVolterra (W.curvature r))) (ancestorExp (-(Bc r)) (W.curvature r))
    let Y := fun r => motherJetNorm (L r) (R r) (dm (θ r).val) k (ancestorExp (Bm r) (V.physicalPath (θ r))) (ancestorExp (Bm r) (cellVolterra (Z r))) (ancestorExp (Bm r) (Z r))
    Integrable S (timeMeasure T) → MemLp X 2 (timeMeasure T) → MemLp Y 2 (timeMeasure T) →
    |∫ r,S r ∂timeMeasure T|≤((6+k)*K1+2*K2)*Real.exp (-δ)*Real.sqrt (∫ r,X r^2 ∂timeMeasure T)*
      Real.sqrt (∫ r,Y r^2 ∂timeMeasure T) := by
  intro S θ Z Bc Bm X Y hS hX hY
  have xn (r : ℝ) : 0≤X r := by
    have := (hp (θ r).val (θ r).property).2
    dsimp only [X,childJetNorm]; positivity
  have yn (r : ℝ) : 0≤Y r := by
    have := (hp (θ r).val (θ r).property).1
    dsimp only [Y,motherJetNorm,twoTiltNorm]; positivity
  apply shell_time_cauchy _ S X Y _ (by positivity) hS hX hY
    (Eventually.of_forall xn) (Eventually.of_forall yn)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := T.val))] with r hr
  have ht := mem_Icc_of_Ioc hr
  have H := joint_wall_weighted_observation_cost lm lc dm dc vm vc em ec Mc Mm f g W V hs hp hn
    (B (s+r)) (x r) (y r) (qt r) (L r) (R r) u k K1 K2 δ r hk h1 h2 ht (hx r ht) (hy r ht) (hsep r ht) (hqt r ht) (hU r ht)
  apply H.trans_eq
  dsimp only [X,Y,θ,Z,Bc,Bm]
  simp only [projIcc_of_mem T.property ht]
  ac_rfl
end KS.Stability
