import KS.Stability.Reverse.JointActualNormalizedPhase
open Set Filter MeasureTheory
namespace KS.Stability

/-- At every finite minimizing phase, including in the transition shell,
the rank defect from replacing ψ² by ψ costs one inverse sampling width.
Only points with nonzero physical cutoff need an amplitude bound. -/
theorem reverse_joint_all_phase_rank_refund (v ψ F : ℝ→ℝ) (cv : Continuous v)
    (cw : Continuous ψ) (ck : HasCompactSupport ψ) (cf : Continuous F)
    {A L : ℝ} (ap : 0≤A) (lp : 0<L) (pp : ∀ x,0≤ψ x)
    (lip : ∀ x, |ψ x-ψ 0|≤L*|x|) (amp : ∀ x,ψ x≠0 → |v x|≤A)
    (i0 : Integrable (fun x => |F x|)) (i1 : Integrable (fun x => |x| *|F x|))
    (i2 : Integrable (fun x => |x|^2*|F x|))
    (orth : (∫ x,ψ x^2*v x*F x)=0) :
    |∫ x,ψ x*v x*F x|≤A*L*((∫ x,|F x|)+(∫ x,|x| *|F x|)+(∫ x,|x|^2*|F x|)) := by
  let G := fun x => ψ x*v x*F x
  let H := fun x => ψ x^2*v x*F x
  have K : HasCompactSupport G := (ck.mul_right (f':=v)).mul_right (f':=F)
  have ih : HasCompactSupport H := by
    have K' := ((ck.mul_right (f':=ψ)).mul_right (f':=v)).mul_right (f':=F)
    simpa only [H,pow_two,Pi.mul_def] using K'
  have gI : Integrable G := (show Continuous G from (cw.mul cv).mul cf).integrable_of_hasCompactSupport K
  have hI : Integrable H := (show Continuous H from ((cw.pow 2).mul cv).mul cf).integrable_of_hasCompactSupport ih
  let Z := fun x => |F x|+|x| *|F x|+|x|^2*|F x|
  have zi : Integrable Z := (i0.add i1).add i2
  have intZ : (∫ x,Z x)=(∫ x,|F x|)+(∫ x,|x| *|F x|)+(∫ x,|x|^2*|F x|) := by
    dsimp only [Z]; rw [integral_add (f:=fun x => |F x|+|x| *|F x|) (g:=fun x => |x|^2*|F x|) (i0.add i1) i2,integral_add i0 i1]
  have upper (x : ℝ) : ψ x≤ψ 0+L*|x| := by linarith only [(abs_le.mp (lip x)).2]
  let q := if ψ 0≤L then 0 else (ψ 0)⁻¹
  have eq : (∫ x,G x)=(∫ x,G x-q*H x) := by rw [integral_sub gI (hI.const_mul q),integral_const_mul,show (∫ x,H x)=0 from orth,mul_zero,sub_zero]
  have dom (x : ℝ) : |G x-q*H x|≤A*L*Z x := by
    have zpos : 0≤Z x := by dsimp [Z]; positivity
    by_cases zero : ψ x=0
    · simp [G,H,zero]; positivity
    have vh := amp x zero
    have xp := abs_nonneg x
    have fp := abs_nonneg (F x)
    have z1 : (1+|x|)*|F x|≤Z x := by dsimp [Z]; nlinarith only [mul_nonneg (sq_nonneg |x|) fp]
    have z2 : (|x|+|x|^2)*|F x|≤Z x := by dsimp [Z]; nlinarith only [fp]
    rcases le_or_gt (ψ 0) L with small|large
    · rw [show q=0 from ite_eq_left small,zero_mul,sub_zero]
      dsimp only [G]; rw [abs_mul,abs_mul,abs_of_nonneg (pp x)]
      have b : ψ x≤L*(1+|x|) := by linarith only [upper x,small]
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul b vh (abs_nonneg _) (by positivity)) fp,
        mul_le_mul_of_nonneg_left z1 (mul_nonneg ap lp.le)]
    · have hpos := lp.trans large
      have v : G x-q*H x=ψ x*((ψ 0-ψ x)/ψ 0)*v x*F x := by
        dsimp only [G,H,q]; rw [ite_eq_right (not_le.mpr large)]; field_simp [hpos.ne']
      rw [v,abs_mul,abs_mul,abs_mul,abs_div,abs_of_nonneg (pp x),abs_of_pos hpos,abs_sub_comm (ψ 0)]
      have boundψ : ψ x/ψ 0≤1+|x| := (div_le_iff₀ hpos).mpr (by nlinarith only [upper x,mul_le_mul_of_nonneg_right large.le xp])
      have a : ψ x*(|ψ x-ψ 0|/ψ 0)≤(1+|x|)*(L*|x|) := by
        rw [show ψ x*(|ψ x-ψ 0|/ψ 0)=(ψ x/ψ 0)*|ψ x-ψ 0| by ring]
        exact mul_le_mul boundψ (lip x) (abs_nonneg _) (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul a vh (abs_nonneg _) (by positivity)) fp,
        mul_le_mul_of_nonneg_left z2 (mul_nonneg ap lp.le)]
  change |∫ x,G x|≤_
  rw [eq,←intZ,←integral_const_mul]
  exact (abs_integral_le_integral_abs (f:=fun x => G x-q*H x)).trans
    (integral_mono (gI.sub (hI.const_mul q)).abs (zi.const_mul _) dom)
end KS.Stability
