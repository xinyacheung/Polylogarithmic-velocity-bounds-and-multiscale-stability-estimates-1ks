import KS.Stability.ShockProfiles.ShootingConcreteRoot
import KS.Stability.ShockProfiles.ShootingWholeWave
import KS.Stability.FiniteIntervals.HLTrueSeriesTailCap
open Complex Set Metric
namespace KS.Stability.ShotIntegerCertificate
/-- The selected odd whole-line profile, with all four derivatives and
both far-field states, uses the same very small physical diffusion. -/
theorem actual_odd_shock_profile {ε : ℝ} (ep : 0≤ε) (small : ε≤1/10^19) :
    ∃ r : ℝ,99/100≤r ∧ r≤1 ∧ r^3+ε*r=1 ∧
    let u : ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    ∃ p∈closedBall centerP (1/10^10:ℝ),
    let G:=fun (j : ℕ) (x : ℝ)=>(∑' n,shockSpatialLayer ε u (shotArg p) j n x).re
    let U:=shockExtend (-1) (fun x=> -1+G 0 x)
    let V:=shockExtend 1 (G 1)
    let W:=shockExtend (-1) (G 2)
    let Y:=shockExtend 1 (G 3)
    let Z:=shockExtend (-1) (G 4)
    U 0=0 ∧ W 0=0 ∧
    (∀ x,U (-x)= -U x ∧ HasDerivAt U (V x) x ∧ HasDerivAt V (W x) x ∧
      HasDerivAt W (Y x) x ∧ HasDerivAt Y (Z x) x ∧ Z x+ε*W x+U x*V x=0) ∧
    (∀ x,0≤x → |U x+1|≤6*Real.exp (-(1/3:ℝ)*x) ∧ |U (-x)-1|≤6*Real.exp (-(1/3:ℝ)*x)) := by
  obtain ⟨r,rl,ru,rt,p,hp,h0,h2⟩:=actual_shooting_root ep small
  refine ⟨r,rl,ru,rt,?_⟩; intro u
  refine ⟨p,hp,?_⟩; intro G U V W Y Z
  have sm : ε≤1/100:=small.trans (by norm_num)
  obtain ⟨s,sl,su,st,ode⟩:=shock_series_real_spatial_ode ep sm
  have same:=shot_root_unique ep (show 0≤r by linarith) (show 0≤s by linarith) rt st
  subst s
  have sub : closedBall centerP (1/10^10:ℝ)⊆closedBall centerP (shotR:ℝ) := Metric.closedBall_subset_closedBall (by norm_num [shotR])
  have disk:=(whole_arg (sub hp)).2.le
  let f:=fun x=> -1+G 0 x
  have D (x : ℝ) (hx : 0≤x):=ode (shotArg p) disk x
    (show x∈Ioi (-Real.log 2) by exact (neg_neg_of_pos (Real.log_pos (by norm_num))).trans_le hx)
  change G 0 0=1 at h0
  change G 2 0=0 at h2
  have f0 : f 0=0 := by dsimp [f];linarith
  have whole:=shock_shooting_whole_wave ε f (G 1) (G 2) (G 3) (G 4)
    (fun x hx=>(D x hx).1) (fun x hx=>(D x hx).2.1 1) (fun x hx=>(D x hx).2.1 2)
    (fun x hx=>(D x hx).2.1 3) (fun x hx=>(D x hx).2.2.2) f0 h2
  refine ⟨by simpa [U,shockExtend] using f0,by simpa [W,shockExtend] using h2,whole,?_⟩
  intro x hx
  have tail:=(Complex.abs_re_le_norm _).trans (finite_HL_true_series_tail_cap ep sm rl ru rt _ disk x hx 0 (by decide))
  have pos : |U x+1|≤6*Real.exp (-(1/3:ℝ)*x) := by simpa [U,shockExtend,not_lt.mpr hx] using tail
  refine ⟨pos,?_⟩
  have odd : U (-x)= -U x := (whole x).1
  rw [odd,show -U x-1= -(U x+1) by ring,abs_neg]
  exact pos

end KS.Stability.ShotIntegerCertificate
