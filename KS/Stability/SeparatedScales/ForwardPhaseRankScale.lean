import KS.Stability.Flanks.VarianceSum
open Set MeasureTheory Filter
namespace KS.Stability.ForwardPhase

theorem scheduled_rad_power {V:ℝ} (v1:1≤V):
    let h:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)
    let rad:=h*V*V^(1/12000:ℝ)
    0<h ∧ 0<rad ∧ V^(1+2/24000:ℝ)≤rad^3:=by
  intro h rad
  have vp:=zero_lt_one.trans_le v1
  have H:h=V^(-(7/12):ℝ):=by dsimp only [h];rw [←Real.rpow_mul_natCast vp.le,←Real.rpow_add vp];norm_num
  have R:rad=V^(5/12+1/12000:ℝ):=by
    dsimp only [rad];rw [H,show V^(-(7/12):ℝ)*V=V^(5/12:ℝ) by
      conv_lhs=>rhs;rw [←Real.rpow_one V]
      rw [←Real.rpow_add vp];norm_num,←Real.rpow_add vp]
  rw [H,R];refine ⟨by positivity,by positivity,?_⟩
  rw [←Real.rpow_natCast _ 3,←Real.rpow_mul vp.le]
  exact Real.rpow_le_rpow_of_exponent_le v1 (by norm_num)

theorem scheduled_rank_rate {V k C Z M rad:ℝ} (v1:1≤V) (kp:0<k) (rp:0<rad) (ku:k^3≤V)
    (wide:V^(1+2/24000:ℝ)≤rad^3):
    (k^3/4)*(((3+Z)*V)*(C/(k*rad))*M)^2≤
      (((3+Z)*C*M)^2/4)*rad*V^(2-2/24000:ℝ):=by
  have vp:=zero_lt_one.trans_le v1
  have kV:k≤V:=by
    rcases le_or_gt k 1 with h|h
    · exact h.trans v1
    · exact (show k≤k^3 by nlinarith only [mul_nonneg (sub_nonneg.mpr h.le) (show 0≤k*(k+1) by positivity)]).trans ku
  have ex:V^(1+2/24000:ℝ)*V^(2-2/24000:ℝ)=V^3:=by rw [←Real.rpow_add vp];norm_num
  have D:k*V^2≤rad^3*V^(2-2/24000:ℝ):=calc
    _ ≤ V*V^2:=mul_le_mul_of_nonneg_right kV (sq_nonneg _)
    _ = V^(1+2/24000:ℝ)*V^(2-2/24000:ℝ):=by rw [ex];ring
    _ ≤ _:=mul_le_mul_of_nonneg_right wide (Real.rpow_nonneg vp.le _)
  have div:k*V^2/rad^2≤rad*V^(2-2/24000:ℝ):=(div_le_iff₀ (sq_pos_of_pos rp)).mpr (by nlinarith only [D])
  calc
    _=(((3+Z)*C*M)^2/4)*(k*V^2/rad^2):=by field_simp [kp.ne',rp.ne']
    _≤_:=by nlinarith only [mul_le_mul_of_nonneg_left div (by positivity : 0≤((3+Z)*C*M)^2/4)]

theorem aggregate_rank {ι:Type*} (I:Finset ι) {V h B G:ℝ} (vp:0<V) (hp:0<h) (bp:0≤B)
    (lo hi:ι→ℝ):
    let T:=h*V^(1/6000:ℝ)
    let rad:=h*V*V^(1/12000:ℝ)
    let R:=B*rad*V^(2-2/24000:ℝ)
    (I.card:ℝ)*(V^2*rad)≤G*T*V^(3-1/24000:ℝ) →
    (∀ i∈I,hi i-lo i≤T) →
    (∑ i∈I,∫ _t in lo i..hi i,R)≤G*B*T*rad*V^(2-1/24000:ℝ):=by
  intro T rad R start len
  apply (macro_flank_variance_sum I vp hp bp (fun i=>∫ _t in lo i..hi i,R) start ?_).2
  intro i hi'
  rw [intervalIntegral.integral_const,smul_eq_mul]
  have pos:0≤R:=by dsimp only [R,rad];positivity
  exact (mul_le_mul_of_nonneg_right (len i hi') pos).trans_eq (by dsimp only [R];ring)
end KS.Stability.ForwardPhase
