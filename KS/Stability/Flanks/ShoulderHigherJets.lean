import KS.Stability.Reverse.JointShapeInteriorJets
open Set MeasureTheory
namespace KS.Stability

/-- On any buffered part of the plateau, use its own physical curvature
and the parent smoothing scale. No value or first-order fit is used. -/
theorem macro_flank_shoulder_higher_jets (f : ℝ→ℝ) (cf : ContDiff ℝ 6 f)
    {k θ C l u x : ℝ} (kp : 0<k) (tp : 0<θ) (t1 : θ≤1) (cp : 0≤C)
    (lx : l≤x) (room : x+16*(θ^4/k)≤u)
    (cost : (∫ y in l..u,(iteratedDeriv 2 f y)^2)≤C^2*k^9*θ^30)
    (six : ∀ y∈Icc x (x+16*(θ^4/k)),|iteratedDeriv 6 f y|≤C*k^9) :
    |iteratedDeriv 2 f x|≤99361*C*k^5*θ^13 ∧
    |iteratedDeriv 3 f x|≤6210*C*k^6*θ^9 ∧
    |iteratedDeriv 4 f x|≤388*C*k^7*θ^5 := by
  let s:=θ^4/k
  have sp : 0<s:=by dsimp only [s];positivity
  have xu : x≤x+16*s:=by linarith only [sp]
  let g:=iteratedDeriv 2 f
  have cg : ContDiff ℝ 4 g:=by
    change ContDiff ℝ 4 (iteratedDeriv 2 f)
    simpa [iteratedDeriv_succ,iteratedDeriv_zero] using
      (show ContDiff ℝ 4 (deriv (deriv f)) from cf.deriv'.deriv')
  have sub:=intervalIntegral.integral_mono_interval (μ:=volume) (f:=fun y=>(g y)^2)
    lx xu room (Filter.Eventually.of_forall (fun _=>sq_nonneg _)) ((cg.continuous.pow 2).intervalIntegrable _ _)
  have short : (∫ y in x..(x+16*s),(g y)^2)≤s*(C*k^5*θ^13)^2:=by
    exact (sub.trans cost).trans_eq (by dsimp only [s];field_simp)
  have four (y : ℝ) (hy : y∈Icc x (x+16*s)) : |iteratedDeriv 4 g y|≤C*k^9:=by
    simpa only [g,iteratedDeriv_succ,iteratedDeriv_zero] using six y hy
  obtain ⟨a,b,c⟩:=reverse_joint_shape_interior_jets g cg sp (by positivity) (by positivity) short four x ⟨le_rfl,xu⟩
  have p16 : θ^16≤θ^13:=pow_le_pow_of_le_one tp.le t1 (by decide)
  have p12 : θ^12≤θ^9:=pow_le_pow_of_le_one tp.le t1 (by decide)
  have p8 : θ^8≤θ^5:=pow_le_pow_of_le_one tp.le t1 (by decide)
  have eq2 : s^4*(C*k^9)=C*k^5*θ^16:=by dsimp only [s];field_simp
  have eq3 : s^3*(C*k^9)=C*k^6*θ^12:=by dsimp only [s];field_simp
  have eq4 : s^2*(C*k^9)=C*k^7*θ^8:=by dsimp only [s];field_simp
  have e3 : C*k^5*θ^13/s=C*k^6*θ^9:=by dsimp only [s];field_simp
  have e4 : C*k^5*θ^13/s^2=C*k^7*θ^5:=by dsimp only [s];field_simp
  have a':=mul_le_mul_of_nonneg_left p16 (show 0≤C*k^5 by positivity)
  have b':=mul_le_mul_of_nonneg_left p12 (show 0≤C*k^6 by positivity)
  have c':=mul_le_mul_of_nonneg_left p8 (show 0≤C*k^7 by positivity)
  simp only [div_eq_mul_inv] at b c e3 e4
  have two : |g x|≤99361*C*k^5*θ^13:=by linarith only [a,a',eq2]
  have three : |deriv g x|≤6210*C*k^6*θ^9:=by linarith only [b,b',eq3,e3]
  have four' : |iteratedDeriv 2 g x|≤388*C*k^7*θ^5:=by linarith only [c,c',eq4,e4]
  exact ⟨two,by simpa only [g,iteratedDeriv_succ,iteratedDeriv_zero] using three,
    by simpa only [g,iteratedDeriv_succ,iteratedDeriv_zero] using four'⟩
end KS.Stability
