import KS.Stability.Reverse.JointBadPhysicalSquares
import KS.Stability.Reverse.JointBadPhysicalCap
import KS.Stability.FiniteIntervals.HLReceiverPointData
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem macro_flank_receiver_bad_prices {δ : ℝ} (hd : 0<δ) (hs : δ≤1/3) :
    ∃ B m : ℝ,0≤B ∧ 1≤m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {V D α : ℝ} (p : HLProtectedReceiver φ hφ V D α) (hV : 1≤V),m≤V → 0≤D →
    ∀ {t x : ℝ}, t∈Icc p.start p.finish → |x-p.center t|≤3*p.width → ∀ c : ℝ,0≤c →
    let r:=V^(-1/3+δ)
    let rp:=Real.rpow_pos_of_pos (zero_lt_one.trans_le hV) (-1/3+δ)
    let q:=physicalTwoFlankWeight φ hφ r rp (V^(1-c)) (31/25) (5/4)
    let a:=deriv (fun y=> -(Real.log (q t y))/2)
    let U:=physicalKSHeightSlope φ hφ t
    146*(a x)^4+36*(deriv a x)^2≤B*V^(4/3+4*c) ∧
      |deriv U x/2+(deriv (fun s=>q s x) t+U x*deriv (q t) x)/(2*q t x)|≤B*V^(4/3+4*c) := by
  obtain ⟨C,c1,jets⟩:=physicalKS_four_local_jets_of_amplitude_protected_past
  have h₀ : (0:ℝ)≤31/25:=by norm_num
  have h₁ : (31/25:ℝ)<5/4:=by norm_num
  have hp : (0:ℝ)<1-3*(5/4:ℝ)^4/20:=by norm_num
  obtain ⟨b,m,bp,m1,spat⟩:=reverse_joint_bad_physical_squares h₀ h₁ hp (zero_le_one.trans c1) hd
  obtain ⟨f,fp,mat⟩:=reverse_joint_bad_physical_cap h₀ h₁ hp (zero_le_one.trans c1)
  refine ⟨max b f,m,bp.trans (le_max_left ..),m1,?_⟩
  intro φ hφ V D α p hV active D0 t x ht hx c hc r rp q a U
  have info:=finite_HL_receiver_point_data p hV ht hx
  have past:=info.2.2.1
  have jet:=jets φ hφ p.layer.speed t x V hV past.2.1 past.2.2
  have tp : 0<t:=past.2.1.trans_le (sub_le_self _ (by positivity))
  have age : 1≤V^D:=Real.one_le_rpow hV D0
  have prod : 1≤V^D*V:=one_le_mul_of_one_le_of_one_le age hV
  have w0 : 0≤p.width:=by linarith only [hx,abs_nonneg (x-p.center t)]
  have r1 : r≤1:=Real.rpow_le_one_of_one_le_of_nonpos hV (by linarith only [hs])
  have close (y : ℝ) (dist : |x-y|≤2*r) : |physicalKSHeightSlope φ hφ t y-p.layer.speed|≤V:=by
    have pos:=abs_sub_le y x (p.center t)
    rw [abs_sub_comm y x] at pos
    have P:=p.foot t ht y (by linarith only [pos,dist,hx,r1,w0,prod])
    have H:=P.2.2 0 (by constructor <;> norm_num) 0 (by constructor <;> norm_num)
    simpa only [mul_zero,add_zero] using H
  have bound (z : ℝ) (hz : z∈Icc (1:ℝ) 2) : |z|≤2:=by rw [abs_of_pos (zero_lt_one.trans_le hz.1)];exact hz.2
  have wings (v : ℝ) (hv : |v|=r) (y : ℝ) (hy : v⁻¹*(x-y)∈Icc (1:ℝ) 2) :
      |physicalKSHeightSlope φ hφ t y-p.layer.speed|≤V:=by
    apply close
    have vn : v≠0:=by intro z;rw [z,abs_zero] at hv;exact rp.ne' hv.symm
    have H:=mul_le_mul_of_nonneg_left (bound _ hy) (abs_nonneg v)
    rwa [←abs_mul,←mul_assoc,mul_inv_cancel₀ vn,one_mul,hv,mul_comm r] at H
  have L:=wings r (abs_of_pos rp)
  have R:=wings (-r) (by rw [abs_neg,abs_of_pos rp])
  have jj : ∀ i : ℕ,1 ≤ i → i ≤ 4 → |iteratedDeriv i U x|≤C*V^(1+(i:ℝ)/3):=fun i u v=>jet i ⟨u,v⟩
  have P:=(spat φ hφ tp x V c p.layer.speed hV active hc L R jj).1
  have M:=mat φ hφ tp x V c δ p.layer.speed hV hc hd.le info.2.2.2 L R jj
  exact ⟨P.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (zero_le_one.trans hV) _)),
    M.trans (mul_le_mul (le_max_right ..) (Real.rpow_le_rpow_of_exponent_le hV (by linarith only [hc])) (Real.rpow_nonneg (zero_le_one.trans hV) _) (fp.trans (le_max_right ..)))⟩
end KS.Stability


