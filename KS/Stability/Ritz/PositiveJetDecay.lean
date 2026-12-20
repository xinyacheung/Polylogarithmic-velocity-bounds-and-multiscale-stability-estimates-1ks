import KS.Stability.ShockProfiles.ShootingActualWholeProfile
open Complex Set Metric
namespace KS.Stability.ShotIntegerCertificate
/-- Uniform right tail of jets through order four on the same shooting
root. Orders three and four use the integrated and differentiated exact
wave equations, not an extrapolation from finite shooting sums. -/
theorem actual_shooting_jet_decay {ε r : ℝ} (ep : 0≤ε) (small : ε≤1/100)
    (rl : 99/100≤r) (ru : r≤1) (rt : r^3+ε*r=1) :
    let u : ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    ∀ ζ : ℂ, ‖ζ‖≤1/2 →
    let G:=fun (j : ℕ) (x : ℝ)=>(∑' n,shockSpatialLayer ε u ζ j n x).re
    let P:=fun x=> -1+G 0 x
    ∀ x≥0,let δ:=Real.exp (-(1/3:ℝ)*x)
      |P x|≤7 ∧ |G 1 x|≤100*δ ∧ |G 2 x|≤100*δ ∧ |G 3 x|≤100*δ ∧ |G 4 x|≤100*δ := by
  intro u ζ zp G P x xp δ
  obtain ⟨s,sl,su,st,ode⟩:=shock_series_real_spatial_ode ep small
  have eq:=shot_root_unique ep (show 0≤r by linarith) (show 0≤s by linarith) rt st
  subst s
  have d:=(ode ζ zp x (show x∈Ioi (-Real.log 2) from (neg_neg_of_pos (Real.log_pos (by norm_num))).trans_le xp)).2.2
  change 2*G 3 x+2*ε*G 1 x+(P x)^2=1 ∧ G 4 x+ε*G 2 x+P x*G 1 x=0 at d
  have l (j) (hj : j≤2) : |G j x|≤6*δ:=(Complex.abs_re_le_norm _).trans
    (finite_HL_true_series_tail_cap ep small rl ru rt ζ zp x xp j hj)
  have dp : 0≤δ:=(Real.exp_pos _).le
  have d1 : δ≤1:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) xp)
  have p7 : |P x|≤7:=(abs_add_le (-1:ℝ) (G 0 x)).trans (by have z:=l 0 (by decide);norm_num;linarith)
  have p1 : |1+P x|≤6*δ:=by simpa only [P,show ∀ z:ℝ,1+(-1+z)=z by intro z;ring] using l 0 (by decide)
  have q1 : |1-P x|≤8:=(abs_sub _ _).trans (by rw [abs_one];linarith)
  have f : |1-(P x)^2|≤48*δ:=by
    rw [show 1-(P x)^2=(1+P x)*(1-P x) by ring,abs_mul]
    exact (mul_le_mul p1 q1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have eps (j) (hj : j≤2) : |ε*G j x|≤6*δ:=by
    rw [abs_mul,abs_of_nonneg ep]
    exact (mul_le_mul_of_nonneg_left (l j hj) ep).trans (mul_le_of_le_one_left (by positivity) (by linarith))
  have pA : |P x*G 1 x|≤42*δ:=by
    rw [abs_mul]
    exact (mul_le_mul p7 (l 1 (by decide)) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have c := abs_le.mp f
  have e1:=abs_le.mp (eps 1 (by decide))
  have e2:=abs_le.mp (eps 2 (by decide))
  have ua:=abs_le.mp pA
  refine ⟨p7,(l 1 (by decide)).trans (by linarith),(l 2 (by decide)).trans (by linarith),abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [c.1,c.2,e1.1,e1.2,e2.1,e2.2,ua.1,ua.2,d.1,d.2,dp]
end KS.Stability.ShotIntegerCertificate