import KS.Stability.SeparatedScales.ForwardPhasePhysicalSix
import KS.Stability.Ritz.PositiveJetDecay
import KS.Stability.ShockProfiles.ShootingConcreteRoot
import KS.Stability.ShockProfiles.SeriesTrueAllDegrees
open Set MeasureTheory Complex Metric Filter
open scoped Topology
namespace KS.Stability.ForwardPhase
open ShotIntegerCertificate

noncomputable def profile (p:ℝ×ℝ) : ℝ→ℝ:=shockExtend (-1) (fun x=> -1+(∑' n,shockSpatialLayer 0 z (shotArg p) 0 n x).re)

theorem pure_rate {r:ℝ} (rl:99/100≤r) (rt:r^3+0*r=1):r=1:=
  shot_root_unique (ε:=0) (by norm_num) (by linarith) (by norm_num) rt (by norm_num)

theorem profile_tail {p:ℝ×ℝ} (hp:p∈closedBall centerP (1/10^10:ℝ)) {x:ℝ} (xp:0<x):
    |deriv (profile p) x/2-(sixV (shotArg p) x).re|≤0.005*Real.exp (-(7/2)*x):=by
  obtain ⟨r,rl,ru,rt,bound⟩:=shock_series_true_all_degrees (ε:=0) (by norm_num) (by norm_num)
  rw [pure_rate rl rt] at bound
  simp only [one_pow,mul_one,mul_zero,add_zero] at bound
  have cap:=(whole_arg ((Metric.closedBall_subset_closedBall (by norm_num [shotR]):closedBall centerP (1/10^10:ℝ)⊆closedBall centerP (shotR:ℝ)) hp)).2.le
  have sq:=Complex.sq_norm z
  change ‖z‖^2=(1/2)*(1/2)+(Real.sqrt 3/2)*(Real.sqrt 3/2) at sq
  have zcap:‖z‖≤101/100:=by nlinarith only [sq,Real.sq_sqrt (by norm_num : (0:ℝ)≤3),norm_nonneg z]
  let q:=fun y:ℝ=> -1+(∑' n,shockSpatialLayer 0 z (shotArg p) 0 n y).re
  have H:profile p=ᶠ[𝓝 x] q:=by
    filter_upwards [Ioi_mem_nhds xp] with y hy
    exact ite_eq_right (not_lt.mpr hy.le)
  rw [H.deriv_eq]
  exact six_true_price _ cap zcap bound x xp.le
end KS.Stability.ForwardPhase
