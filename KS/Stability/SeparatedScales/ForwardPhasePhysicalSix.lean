import KS.Stability.SeparatedScales.ForwardPhaseIntegrals
import KS.Stability.SeparatedScales.ForwardPhaseTailSeven
import KS.Stability.ShockProfiles.SeriesReality
open Complex Set MeasureTheory Finset
namespace KS.Stability.ForwardPhase

theorem finite_layers (f:Mode→ℂ):
    total modes f=∑ n∈range 6,∑ k:Fin (n+2),f (n+1,k.val):=by
  simp [total,modes,List.range_succ,Finset.sum_range_succ,Fin.sum_univ_succ]; ring

theorem six_layer_jet (ζ:ℂ) (x:ℝ):
    2*sixV ζ x=∑ n∈range 7,RitzMode.value (RitzMode.powerLayer (ritzTrueLayer 0 z ζ) 1 n) x 1:=by
  let l:=RitzMode.powerLayer (ritzTrueLayer 0 z ζ) 1
  let raw:=fun n=>RitzMode.value (l n) x 1
  have E (n:ℕ):raw n=∑ k:Fin (n+1),entry ζ n k.val*(-beta (n,k.val))*ex (n,k.val) x:=by
    change RitzMode.value (RitzMode.powerLayer _ _ _) _ _=_
    rw [←ritz_bin_power_value]
    simp only [ritzBinValue,RitzMode.eval,ex,beta,entry,pow_one]
  have zero:raw 0=0:=by rw [E];simp [beta,ritzRate]
  change 2*sixV ζ x=∑ n∈range (6+1),raw n
  rw [Finset.sum_range_succ',zero,add_zero,sixV,finite_layers,Finset.mul_sum]
  apply sum_congr rfl;intro n hn;rw [Finset.mul_sum,E];apply sum_congr rfl;intro k hk
  dsimp only [a,beta];ring

theorem six_true_price (ζ:ℂ) (cap:‖ζ‖≤1/2) (zcap:‖z‖≤101/100)
    (bound:∀ n,shockRowMass (shockCoefficients 0 z) n≤(1/5:ℝ)^n) (x:ℝ) (xp:0≤x):
    let Φ:=fun y:ℝ=> -1+(∑' n,shockSpatialLayer 0 z ζ 0 n y).re
    |deriv Φ x/2-(sixV ζ x).re|≤0.005*Real.exp (-(7/2)*x):=by
  intro Φ
  have H:=physical_jet_tail7 0 z ζ (by norm_num [z]) (by norm_num [z]) zcap cap bound 1 1 (by decide) x xp
  simp only [pow_one,iteratedDeriv_one,←six_layer_jet] at H
  have Re:(2*sixV ζ x).re=2*(sixV ζ x).re:=by norm_num [Complex.mul_re]
  rw [Re] at H
  change |deriv Φ x-2*(sixV ζ x).re|≤_ at H
  rw [show deriv Φ x/2-(sixV ζ x).re=(deriv Φ x-2*(sixV ζ x).re)/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have scale: -(7:ℝ)*z.re*x= -(7/2)*x:=by dsimp [z];ring
  rw [scale] at H
  have positive:=Real.exp_pos (-(7/2)*x)
  linarith only [H,positive]
end KS.Stability.ForwardPhase
