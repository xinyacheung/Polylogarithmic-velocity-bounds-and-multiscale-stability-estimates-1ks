import KS.Stability.Ritz.FiniteCellFields
import KS.Stability.Ritz.ResidualAtArgument
open Finset Complex Metric
namespace KS.Stability.RitzFiniteFields

noncomputable def truncJet (ε:ℝ) (z ζ:ℂ) (p j:ℕ) (x:ℝ) : ℝ :=
  (∑ n∈range 33,RitzMode.value (RitzMode.powerLayer (ritzTrueLayer ε z ζ) p n) x j).re

theorem finite_source_fields (ε:ℝ) (z ζ:ℂ) (x:ℝ) :
    let S:=fun p j=>truncJet ε z ζ p j x
    (ritzFiniteEval z (ritzPotentialModes ε z ζ) x).re =
      -(3/40)*S 4 4-S 1 1/2+(3/40)*S 5 1-(3/40)*ε*S 4 2 ∧
    (ritzFiniteEval z (ritzSecondModes ε z ζ) x).re = (3/10)*S 4 2 ∧
    (ritzFiniteEval z (wt ε z ζ) x).re = 1-(3/20)*S 4 0 := by
  intro S
  obtain ⟨V,D⟩:=ritz_finite_form_eval ε z ζ x
  simp_rw [ritz_finite_jet_eval] at V D
  have w : ritzFiniteEval z (wt ε z ζ) x = 1-(3/20:ℂ)*ritzFiniteEval z (ritzJetCoeffs ε z ζ 4 0) x := by
    have split (n:ℕ) (k:Fin (n+1)) :
        wt ε z ζ n k.val*Complex.exp (-ritzRate z n k.val*x)=
        (if n=0 then (1:ℂ) else 0)*Complex.exp (-ritzRate z n k.val*x)-
        (3/20:ℂ)*(ritzJetCoeffs ε z ζ 4 0 n k.val*Complex.exp (-ritzRate z n k.val*x)) := by
      simp only [wt,ritzJetCoeffs,pow_zero,mul_one];ring
    unfold ritzFiniteEval;simp_rw [split]
    simp only [sum_sub_distrib,mul_sum]
    congr 1
    simp [ite_mul,Finset.sum_ite_eq',ritzRate]
  rw [ritz_finite_jet_eval] at w
  rw [V,D,w]
  dsimp only [S,truncJet]
  norm_num [Complex.mul_re,Complex.div_re,Complex.sub_re,Complex.add_re,Complex.neg_re,Complex.mul_im,Complex.div_im]

theorem finite_weight_at_argument {r ε:ℝ} (ep:0≤ε) (small:ε≤1/10^19) (rl:99/100≤r) (ru:r≤1) (rt:r^3+ε*r=1)
    (p:ℝ×ℝ) (hp:p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ)) (x:ℝ) (hx:0≤x) :
    let z:ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let ζ:=shotArg p
    let U:= -1+(∑' n,shockSpatialLayer ε z ζ 0 n x).re
    |(1-3/20*U^4)-(ritzFiniteEval z (wt ε z ζ) x).re| ≤
      ((3/20)*21^4/4^33)*Real.exp (-33*z.re*x) := by
  intro z ζ U
  have sm : ε≤1/100:=small.trans (by norm_num)
  obtain ⟨s,sl,su,st,hm⟩:=shock_series_true_all_degrees ep sm
  have same:=ShotIntegerCertificate.shot_root_unique ep (show 0≤r by linarith) (show 0≤s by linarith) rt st
  subst s
  have disk := (ShotIntegerCertificate.whole_arg (show p∈closedBall ShotIntegerCertificate.centerP (shotR:ℝ) from (Metric.closedBall_subset_closedBall (by norm_num [shotR])) hp)).2.le
  have hz:=Complex.sq_norm z
  change ‖z‖^2=r/2*(r/2)+(Real.sqrt (3*r^2+4*ε)/2)*(Real.sqrt (3*r^2+4*ε)/2) at hz
  have cap:‖z‖≤101/100:=by
    nlinarith only [hz,Real.sq_sqrt (show 0≤3*r^2+4*ε by positivity),sm,
      mul_nonneg (sub_nonneg.mpr ru) (show 0≤1+r by linarith),norm_nonneg z]
  have H:=ritz_truncated_physical_jets ε z ζ (by change 0≤r/2;linarith) (by change r/2≤1;linarith) cap disk hm 4 0 (by decide) x hx
  simp only [iteratedDeriv_zero,pow_zero,mul_one] at H
  change |U^4-truncJet ε z ζ 4 0 x|≤_*_ at H
  rw [(finite_source_fields ε z ζ x).2.2]
  rw [show (1-3/20*U^4)-(1-3/20*truncJet ε z ζ 4 0 x)=-(3/20)*(U^4-truncJet ε z ζ 4 0 x) by ring,abs_mul]
  have Q:=mul_le_mul_of_nonneg_left H (show (0:ℝ)≤3/20 by norm_num)
  norm_num at Q ⊢
  linarith only [Q]
end KS.Stability.RitzFiniteFields
