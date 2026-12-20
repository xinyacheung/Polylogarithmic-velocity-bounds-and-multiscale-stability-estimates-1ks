import KS.Stability.Flanks.CutJetPrice
import KS.Stability.Reverse.JointViscousDerivativePayment
open Set MeasureTheory Filter
namespace KS.Stability.ForwardPhase

theorem cutoff_cost :
    ∃ B₁ B₃ M:ℝ,0≤B₁ ∧ 0≤B₃ ∧ 0≤M ∧
    ∀ {rad z c d V K:ℝ},0<rad → c≤d → 0≤V → 0≤K →
    ∀ R:ℝ→ℝ,ContDiff ℝ 2 R →
    (∀ x∈Icc c d,|x-z|≤2*rad → |R x|≤4*V ∧ |deriv R x|≤K) →
    let ψ:=macroFlankShapeCutoff rad z
    let cut:=fun x=>6*(deriv ψ x)^2*(deriv R x)^2-
      ((deriv ψ x)^2+4*deriv ψ x*iteratedDeriv 3 ψ x+3*(iteratedDeriv 2 ψ x)^2)*(R x)^2
    (∫ x in c..d,cut x)≤6*B₁*K^2*rad⁻¹+64*B₃*V^2*(rad⁻¹)^3 ∧
    (∫ x in c..d,(ψ x*R x)^2)≤16*M*V^2*rad:=by
  obtain ⟨B₁,B₃,p1,p3,H⟩:=macro_flank_cut_jet_price
  obtain ⟨_,M,_,mp,weight⟩:=macro_flank_shape_cutoff_mass
  refine ⟨B₁,B₃,M,p1,p3,mp,?_⟩
  intro rad z c d V K rp cd vp kp R cr cap ψ cut
  obtain ⟨_,_,shape⟩:=macro_flank_shape_cutoff
  obtain ⟨sc,_,range,_,off,_,_,_⟩:=shape (rad:=rad) (h:=rad/40) (V:=1) rp (by positivity) (by norm_num) (by linarith) z
  have sup:tsupport ψ⊆Icc (z-2*rad) (z+2*rad):=by
    apply closure_minimal _ isClosed_Icc;intro x hx
    by_contra hn;apply (show ψ x≠0 from hx);apply off
    by_contra q;have J:=abs_lt.mp (lt_of_not_ge q);exact hn ⟨by linarith [J.1],by linarith [J.2]⟩
  have zero (x:ℝ) (no:¬|x-z|≤2*rad):ψ x=0 ∧ deriv ψ x=0:=by
    have ns:x∉tsupport ψ:=fun h=>no (abs_le.mpr ⟨by linarith [(sup h).1],by linarith [(sup h).2]⟩)
    exact ⟨image_eq_zero_of_notMem_tsupport ns,deriv_of_notMem_tsupport ns⟩
  have c1:Continuous (deriv ψ):=sc.continuous_deriv (by simp)
  have c2:Continuous (iteratedDeriv 2 ψ):=sc.continuous_iteratedDeriv _ (by simp)
  have c3:Continuous (iteratedDeriv 3 ψ):=sc.continuous_iteratedDeriv _ (by simp)
  have r1:=cr.continuous_deriv (by decide)
  have fC:Continuous cut:=by dsimp only [cut];fun_prop
  let f:=fun x=>(6*K^2)*(deriv ψ x)^2+(64*V^2)*|deriv ψ x*iteratedDeriv 3 ψ x|
  have fc:Continuous f:=by dsimp only [f];fun_prop
  have dom (x:ℝ) (hx:x∈Icc c d):cut x≤f x:=by
    dsimp only [cut,f]
    by_cases h:|x-z|≤2*rad
    · obtain ⟨r,d⟩:=cap x hx h
      have ro: R x^2≤(4*V)^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) r 2
      have do': deriv R x^2≤K^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) d 2
      have Q:=mul_le_mul (neg_le_abs (deriv ψ x*iteratedDeriv 3 ψ x)) ro (sq_nonneg _) (abs_nonneg _)
      nlinarith only [Q,mul_le_mul_of_nonneg_left do' (sq_nonneg (deriv ψ x)),
        mul_nonneg (sq_nonneg (deriv ψ x)) (sq_nonneg (R x)),mul_nonneg (sq_nonneg (iteratedDeriv 2 ψ x)) (sq_nonneg (R x))]
    · rw [(zero x h).2];simp;positivity
  have E:=intervalIntegral.integral_mono_on (μ:=volume) cd (fC.intervalIntegrable c d) (fc.intervalIntegrable c d) dom
  have I1:IntervalIntegrable (fun x=>(6*K^2)*(deriv ψ x)^2) volume c d:=((c1.pow 2).const_mul (6*K^2)).intervalIntegrable c d
  have I3:IntervalIntegrable (fun x=>(64*V^2)*|deriv ψ x*iteratedDeriv 3 ψ x|) volume c d:=((c1.mul c3).abs.const_mul (64*V^2)).intervalIntegrable c d
  have ⟨D1,D3⟩:=H (rad:=rad) (h:=rad/40) (V:=1) rp (by positivity) (by norm_num) (by linarith) z c d cd
  refine ⟨E.trans ?_,?_⟩
  · dsimp only [f];rw [intervalIntegral.integral_add I1 I3,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    nlinarith only [mul_le_mul_of_nonneg_left D1 (by positivity : 0≤6*K^2),mul_le_mul_of_nonneg_left D3 (by positivity : 0≤64*V^2)]
  · have dom2 (x:ℝ) (hx:x∈Icc c d):(ψ x*R x)^2≤(16*V^2)*(ψ x)^2:=by
      by_cases h:|x-z|≤2*rad
      · have ro:=pow_le_pow_left₀ (abs_nonneg _) (cap x hx h).1 2
        rw [sq_abs] at ro
        rw [mul_pow];nlinarith only [mul_le_mul_of_nonneg_left ro (sq_nonneg (ψ x))]
      · simp [(zero x h).1]
    have I:=intervalIntegral.integral_mono_on (μ:=volume) cd (((sc.continuous.mul cr.continuous).pow 2).intervalIntegrable c d)
      (((sc.continuous.pow 2).const_mul (16*V^2)).intervalIntegrable c d) dom2
    rw [intervalIntegral.integral_const_mul] at I
    have mm: (∫ x in c..d,ψ x^2)≤rad*M:=(weight z rad rp).2.2 c d cd
    exact I.trans ((mul_le_mul_of_nonneg_left mm (by positivity : 0≤16*V^2)).trans_eq (by ring))
end KS.Stability.ForwardPhase
