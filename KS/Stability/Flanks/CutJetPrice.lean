import KS.Stability.Flanks.ShapeCutoffMass
open Set MeasureTheory Filter SchwartzMap
open scoped ContDiff Topology
namespace KS.Stability

/-- The two cutoff commutators of the actual relative energy pay
inverse first and third powers of the isolation width. -/
theorem macro_flank_cut_jet_price :
    ∃ B₁ B₃ : ℝ,0≤B₁ ∧ 0≤B₃ ∧ ∀ {rad h V : ℝ},0<rad → 0<h → 0<V → 40*h*V≤rad →
    ∀ z l r : ℝ,l≤r →
    let ψ:=macroFlankShapeCutoff rad z
    (∫ x in l..r,(deriv ψ x)^2)≤B₁*rad⁻¹ ∧
    (∫ x in l..r,|deriv ψ x*iteratedDeriv 3 ψ x|)≤B₃*(rad⁻¹)^3 := by
  obtain ⟨B,bp,shape⟩:=macro_flank_shape_cutoff
  let b:=hLUnitBump
  let J:=∫ x,|deriv (b:ℝ→ℝ) x|
  have jp : 0≤J:=integral_nonneg (fun _=>abs_nonneg _)
  refine ⟨B 1*J,B 3*J,mul_nonneg (bp _) jp,mul_nonneg (bp _) jp,?_⟩
  intro rad h V rp hp vp large z l r lr ψ
  obtain ⟨smooth,ck,_,_,_,jets,_,_⟩:=shape rp hp vp large z
  have D (x : ℝ) : |deriv ψ x|=rad⁻¹*|deriv (b:ℝ→ℝ) (rad⁻¹*(x-z))|:=by
    have H:=(((b.contDiff : ContDiff ℝ 1 (b:ℝ→ℝ)).differentiable (by decide) (rad⁻¹*(x-z))).hasDerivAt).comp x (((hasDerivAt_id x).sub_const z).const_mul rad⁻¹)
    change HasDerivAt ψ (deriv (b:ℝ→ℝ) (rad⁻¹*(x-z))*(rad⁻¹*1)) x at H
    rw [H.deriv,mul_one,abs_mul,abs_of_pos (inv_pos.mpr rp),mul_comm]
  have mass : (∫ x,|deriv ψ x|)=J:=by
    simp_rw [D]
    rw [integral_const_mul,integral_sub_right_eq_self (fun x : ℝ=>|deriv (b:ℝ→ℝ) (rad⁻¹*x)|) z (μ:=volume),
      Measure.integral_comp_mul_left (fun x : ℝ=>|deriv (b:ℝ→ℝ) x|),inv_inv,abs_of_pos rp,smul_eq_mul]
    change rad⁻¹*(rad*J)=J;field_simp
  have cont : Continuous (deriv ψ):=smooth.continuous_deriv (by simp)
  have dc : Continuous (iteratedDeriv 3 ψ):=smooth.continuous_iteratedDeriv 3 (by simp)
  have aj : (∫ x in l..r,|deriv ψ x|)≤J:=by
    rw [←mass,intervalIntegral.integral_of_le lr]
    exact setIntegral_le_integral (cont.abs.integrable_of_hasCompactSupport ck.deriv.abs) (Eventually.of_forall fun _=>abs_nonneg _)
  have bound (g : ℝ→ℝ) (K : ℝ) (gp : Continuous g) (kp : 0≤K) (dom : ∀ x,g x≤|deriv ψ x| *K) :
      (∫ x in l..r,g x)≤J*K:=by
    apply (intervalIntegral.integral_mono_on lr (gp.intervalIntegrable l r) ((cont.abs.mul continuous_const).intervalIntegrable l r) (fun x _=>dom x)).trans
    change (∫ x in l..r,|deriv ψ x| *K)≤J*K
    rw [intervalIntegral.integral_mul_const];exact mul_le_mul_of_nonneg_right aj kp
  constructor
  · have eq1 (x : ℝ) : |deriv ψ x|≤B 1*rad⁻¹:=by simpa only [iteratedDeriv_one,pow_one] using jets 1 x
    apply (bound _ _ (cont.pow 2) (mul_nonneg (bp _) (inv_nonneg.mpr rp.le)) (fun x=>?_)).trans_eq (by ring)
    change (deriv ψ x)^2≤_
    rw [←sq_abs (deriv ψ x),pow_two];exact mul_le_mul_of_nonneg_left (eq1 x) (abs_nonneg _)
  · apply (bound _ _ (cont.mul dc).abs (mul_nonneg (bp _) (pow_nonneg (inv_nonneg.mpr rp.le) 3)) (fun x=>?_)).trans_eq (by ring)
    change |deriv ψ x*iteratedDeriv 3 ψ x|≤_
    rw [abs_mul];exact mul_le_mul_of_nonneg_left (jets 3 x) (abs_nonneg _)
end KS.Stability
