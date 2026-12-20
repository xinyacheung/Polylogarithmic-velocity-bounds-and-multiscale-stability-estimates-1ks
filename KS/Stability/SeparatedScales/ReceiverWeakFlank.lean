import KS.Stability.Reverse.JointBadPhysicalSquares
import KS.Stability.Reverse.JointBadPhysicalCap
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- At the actual weak amplitude K both flanks and the natural jets enter
the full physical material price, with the same radius and weight. -/
theorem separated_scale_receiver_weak_flank (C d : ℝ) (cp : 0≤C) (dp : 0<d) :
    ∃ B J : ℝ,0≤B ∧ 1≤J ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {t X K speed : ℝ},0<t → J≤K →
    let R:=K^(-1/3+d)
    ∀ hr : 0<R,
    let g:=physicalTwoFlankWeight φ hφ R hr K (31/25) (5/4)
    let U:=physicalKSHeightSlope φ hφ t
    let a:=deriv (fun y=> -(Real.log (g t y))/2)
    (∀ y : ℝ,|y-X|≤2*R → |U y-speed|≤K) →
    (∀ (i : ℕ), 1 ≤ i → i ≤ 4 → |iteratedDeriv i U X|≤C*K^(1+(i:ℝ)/3)) →
    146*(a X)^4+36*(deriv a X)^2≤B*K^(4/3:ℝ) ∧ 72*(a X)^2≤B*K^(2/3:ℝ) ∧
      |deriv U X/2+(deriv (fun s=>g s X) t+U X*deriv (g t) X)/(2*g t X)|≤B*K^(4/3:ℝ) := by
  have h₀ : (0:ℝ)≤31/25:=by norm_num
  have h₁ : (31/25:ℝ)<5/4:=by norm_num
  have pos : (0:ℝ)<1-3*(5/4:ℝ)^4/20:=by norm_num
  obtain ⟨B,J,bp,j1,space⟩:=reverse_joint_bad_physical_squares h₀ h₁ pos cp dp
  obtain ⟨D,de,material⟩:=reverse_joint_bad_physical_cap h₀ h₁ pos cp
  refine ⟨max B D,J,bp.trans (le_max_left ..),j1,?_⟩
  intro φ hφ t X K speed ht high R hr g U a close jets
  have K1:=j1.trans high
  have kp:=zero_lt_one.trans_le K1
  have foot (s : ℝ) (hs : |s|=R) (y : ℝ) (hy : s⁻¹*(X-y)∈Icc (1:ℝ) 2) : |U y-speed|≤K := by
    apply close
    have sn : s≠0:=by intro z;rw [z,abs_zero] at hs;exact hr.ne' hs.symm
    have q : |s⁻¹*(X-y)|≤2:=by rw [abs_of_pos (zero_lt_one.trans_le hy.1)];exact hy.2
    have val:=mul_le_mul_of_nonneg_left q (abs_nonneg s)
    rwa [←abs_mul,←mul_assoc,mul_inv_cancel₀ sn,one_mul,hs,abs_sub_comm,mul_comm R] at val
  have left:=foot R (abs_of_pos hr)
  have right:=foot (-R) (by rw [abs_neg,abs_of_pos hr])
  have sp:=space φ hφ ht X K 0 speed K1 high le_rfl left right jets
  have mat:=material φ hφ ht X K 0 d speed K1 le_rfl dp.le (close X (by simpa only [sub_self,abs_zero] using mul_nonneg (by norm_num : (0:ℝ)≤2) hr.le)) left right jets
  simp only [sub_zero,Real.rpow_one,mul_zero,add_zero] at sp mat
  exact ⟨sp.1.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg kp.le _)),
    sp.2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg kp.le _)),
    mat.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg kp.le _))⟩

end KS.Stability
