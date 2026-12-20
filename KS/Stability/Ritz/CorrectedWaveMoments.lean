import KS.Stability.Ritz.ScriptSector
import KS.Stability.Ritz.ContinuousSlots
import KS.Stability.Ritz.PositiveJetDecay
import KS.Stability.Ritz.DecayingCoefficients
import KS.Stability.Ritz.DecayingMoments
open Complex Set Metric MeasureTheory
namespace KS.Stability.ShotIntegerCertificate
/-- Uniform absolute moments of the two literal Ritz-script coefficients
on an actual isolated shooting root, including the zero-viscosity root.
The scalar correction for nonzero diffusion is outside these two slots. -/
theorem actual_shooting_corrected_ritz_moments {ε : ℝ} (ep : 0≤ε) (small : ε≤1/10^19) :
    ∃ r : ℝ,99/100≤r ∧ r≤1 ∧ r^3+ε*r=1 ∧
    let u : ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    ∃ p∈closedBall centerP (1/10^10:ℝ),
    let G:=fun (j : ℕ) (x : ℝ)=>(∑' n,shockSpatialLayer ε u (shotArg p) j n x).re
    let U:=shockExtend (-1) (fun x=> -1+G 0 x)
    let F:=fun x=>(U x)^4
    let V:=fun x=> -(3/40:ℝ)*iteratedDeriv 4 F x-(1/2:ℝ)*deriv U x+(3/40:ℝ)*deriv (fun z=>(U z)^5) x
    let D:=fun x=>(3/10:ℝ)*iteratedDeriv 2 F x
    let Vε:=fun x=>V x-(ε/4)*D x
    U 0=0 ∧ G 2 0=0 ∧ Continuous Vε ∧ Continuous D ∧ IntegrableOn (fun x=>|Vε x| *(1+x)^3) (Ioi 0) ∧ IntegrableOn (fun x=>|D x| *(1+x)) (Ioi 0) := by
  obtain ⟨r,rl,ru,rt,p,hp,h⟩:=actual_odd_shock_profile ep small
  refine ⟨r,rl,ru,rt,?_⟩;intro u
  refine ⟨p,hp,?_⟩;intro G U F V D Vε
  let A:=shockExtend 1 (G 1)
  let B:=shockExtend (-1) (G 2)
  let C:=shockExtend 1 (G 3)
  let W:=shockExtend (-1) (G 4)
  change U 0=0 ∧ B 0=0 ∧ (∀ x,U (-x)= -U x ∧ HasDerivAt U (A x) x ∧ HasDerivAt A (B x) x ∧ HasDerivAt B (C x) x ∧ HasDerivAt C (W x) x ∧ _) ∧ _ at h
  obtain ⟨h0,h2,jets,tail⟩:=h
  have pA (x):= (jets x).2.1
  have aB (x):= (jets x).2.2.1
  have bC (x):= (jets x).2.2.2.1
  have cW (x):= (jets x).2.2.2.2.1
  have disk:=(whole_arg (show p∈closedBall centerP (shotR:ℝ) from (Metric.closedBall_subset_closedBall (by norm_num [shotR])) hp)).2.le
  have smallE : ε≤1/100:=small.trans (by norm_num)
  obtain ⟨K,kp,dom⟩:=shock_ritz_decaying_coefficients (M:=100) (by norm_num)
  have bound (x : ℝ) (xp : 0<x) : |D x|≤K*Real.exp (-(1/3:ℝ)*x) ∧ |V x|≤K*Real.exp (-(1/3:ℝ)*x):=by
    obtain ⟨p7,a100,b100,c100,d100⟩:=actual_shooting_jet_decay ep smallE rl ru rt _ disk x xp.le
    have H:=dom (U x) (A x) (B x) (C x) (W x) (Real.exp (-(1/3:ℝ)*x)) (Real.exp_pos _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) xp.le))
      (by dsimp only [U,shockExtend];rw [ite_eq_right (not_lt.mpr xp.le)];exact p7.trans (by norm_num))
      (by simpa only [A,shockExtend,ite_eq_right (not_lt.mpr xp.le)] using a100)
      (by simpa only [B,shockExtend,ite_eq_right (not_lt.mpr xp.le)] using b100)
      (by simpa only [C,shockExtend,ite_eq_right (not_lt.mpr xp.le)] using c100)
      (by simpa only [W,shockExtend,ite_eq_right (not_lt.mpr xp.le)] using d100)
    obtain ⟨K2,K4,K5⟩:=shock_ritz_quartic_polynomial U A B C W pA aB bC cW x
    dsimp only [D,V,F];rw [K2,K4,K5,(pA x).deriv];exact H
  have jetM (n : ℕ) : Measurable (iteratedDeriv (n+1) F):=by rw [iteratedDeriv_succ];exact measurable_deriv _
  have dm : Measurable D:=measurable_const.mul (jetM 1)
  have vm : Measurable V:=((measurable_const.mul (jetM 3)).sub (measurable_const.mul (measurable_deriv _))).add (measurable_const.mul (measurable_deriv _))
  obtain ⟨cv,cd⟩:=shock_ritz_continuous_slots U A B C W ε pA aB bC cW (fun x=>(jets x).2.2.2.2.2)
  change Continuous V at cv;change Continuous D at cd
  have cvε : Continuous Vε:=cv.sub (continuous_const.mul cd)
  have pay (x:ℝ) (hx:0<x) : |Vε x|≤(K+(ε/4)*K)*Real.exp (-(1/3:ℝ)*x):=by
    obtain ⟨dd,vv⟩:=bound x hx
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤ε/4)]
    exact (add_le_add vv (mul_le_mul_of_nonneg_left dd (by positivity))).trans_eq (by ring)
  exact ⟨h0,by simpa only [B,shockExtend,lt_self_iff_false,ite_false] using h2,cvε,cd,
    (shock_ritz_decaying_moments Vε cvε.measurable (by positivity) pay).1,
    (shock_ritz_decaying_moments D dm kp (fun x hx=>(bound x hx).1)).2⟩
end KS.Stability.ShotIntegerCertificate
