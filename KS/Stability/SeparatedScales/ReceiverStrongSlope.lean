import KS.Stability.SeparatedScales.ReceiverStrongOuterRoom
import KS.Stability.SeparatedScales.ReceiverWeakInputs
import KS.Stability.Reverse.JointMatchedSlopeCap
import KS.Stability.Reverse.JointMatchedScale
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- Supply the slope cap required by the *full* stopped-ancestor
perturbation, including the innermost strong core of the actual wall. -/
theorem separated_scale_receiver_strong_slope (B : ℝ) (bp : 1≤B) {c d : ℝ}
    (hc : 0≤c) (c1 : c≤1) (gap : 4*c/3<d) (d1 : d≤1/3) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ V : ℝ in atTop,∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {D α : ℝ}
    (p : HLProtectedReceiver φ hφ V D α),0≤D → ∀ {t x : ℝ}, t∈Icc p.start p.finish → |x-p.center t|≤3*p.width →
    let K:=V^(1-c)
    let r:=V^(-1/3+d)
    ∀ rp : 0<r, let w:=physicalTwoFlankWeight φ hφ r rp K (31/25) (5/4) t
    let m:=physicalTwoFlankCenter φ hφ r rp t
    let a:=physicalTwoFlankAmplitude φ hφ r rp K t
    let U:=physicalKSHeightSlope φ hφ t
    (receiverWeakFlankPoint φ hφ c d V t x ∨
      ∃ k δ η mₛ s : ℝ,∃ ref : ℕ→ℝ,0<k ∧ K≤k^3 ∧ k^3≤V ∧ 0≤δ ∧ δ≤1 ∧ η≤1/2 ∧
        |a x/k^3-1|≤η ∧ |(m x-mₛ)/k^3|≤η ∧ |(U x-mₛ)/k^3-s|≤δ ∧ |s|≤B ∧
        (∀ (i:ℕ), 1 ≤ i → i ≤ 4 → |iteratedDeriv i U x/(k^3*k^i)-ref i|≤δ) ∧
        ∀ (i:ℕ), 1 ≤ i → i ≤ 4 → |ref i|≤B) →
    (deriv (fun y=> -(Real.log (w y))/2) x)^2≤C*V^(2/3:ℝ) := by
  obtain ⟨Cg,J,cg,j1,core⟩:=reverse_joint_matched_slope_cap (by norm_num : (0:ℝ)≤31/25) (by norm_num : (31/25:ℝ)<5/4) (by norm_num) bp
  obtain ⟨B',_,parent⟩:=separated_scale_receiver_strong_outer_room
  have jp:=zero_lt_one.trans_le j1
  refine ⟨max Cg 1,cg.trans (le_max_left ..),?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_neg_atTop (sub_pos.mpr gap)).eventually_lt_const (by positivity : 0<1/J)] with V V1 small
  intro φ hφ D α p d0 t x ht hx K r rp w m a U branch
  have vp:=zero_lt_one.trans_le V1
  have kp : 0<K:=Real.rpow_pos_of_pos vp _
  have K1 : 1≤K:=Real.one_le_rpow V1 (sub_nonneg.mpr c1)
  have km : K≤V:=by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le V1 (by linarith only [hc] : 1-c≤1))
  have hd : 0≤d:=by linarith only [hc,gap]
  have C1 : 1≤max Cg 1:=le_max_right .. 
  rcases branch with weak|⟨k,δ,η,mₛ,s,ref,kpos,floor,cap,dp,dup,eta,amp,center,value,sb,jets,br⟩
  · have ss:=(weak rp).2.1
    let a':=deriv (fun y=> -(Real.log (w y))/2)
    change 72*(a' x)^2≤V^(2/3-(3/10000000000+2/10000000000:ℝ)/2)/65536 at ss
    have le:=Real.rpow_le_rpow_of_exponent_le V1 (by norm_num : (2/3-(3/10000000000+2/10000000000:ℝ)/2)≤2/3)
    apply le_trans _ (le_mul_of_one_le_left (Real.rpow_nonneg vp.le (2/3:ℝ)) C1)
    change (a' x)^2≤V^(2/3:ℝ)
    linarith only [ss,le,sq_nonneg (a' x),Real.rpow_nonneg vp.le (2/3:ℝ)]
  · have r1 : r≤1:=Real.rpow_le_one_of_one_le_of_nonpos V1 (by linarith only [d1])
    have loc:=parent p V1 d0 ht hx (l:=x) (u:=x) rp r1 (by intro y hy;rw [le_antisymm hy.2 hy.1,sub_self,abs_zero];positivity)
    have info:=(p.foot t ht x (by have q:=mul_nonneg (Real.rpow_nonneg vp.le D) vp.le;linarith only [hx,abs_nonneg (x-p.center t),q])).2.1
    have tp : 0<t:=info.trans_le (sub_le_self _ (by positivity))
    have fin:=reverse_joint_matched_scale V1 hc hd kpos floor
    have sv : V^(4*c/3-d)<1/J:=by simpa only [neg_sub] using small
    have fine:=((mul_le_mul_of_nonneg_left (fin.1.trans sv.le) jp.le).trans_eq (by field_simp : J*(1/J)=1))
    have ans:=core φ hφ r K V k p.layer.speed rp kp km kpos tp x δ η mₛ s ref dp dup eta amp center value sb jets br
      (loc.2.1 x ⟨le_rfl,le_rfl⟩) (loc.2.2.1 x ⟨le_rfl,le_rfl⟩) fine
    have kk:=Real.rpow_le_rpow (pow_nonneg kpos.le 3) cap (by norm_num : (0:ℝ)≤2/3)
    have eq : (k^3)^(2/3:ℝ)=k^2:=by rw [←Real.rpow_natCast k 3,←Real.rpow_mul kpos.le];norm_num
    rw [eq] at kk
    exact ans.trans (mul_le_mul (le_max_left ..) kk (sq_nonneg _) (cg.trans (le_max_left ..)))

end KS.Stability
