import KS.Stability.Flanks.VarianceSum
open Set MeasureTheory Filter
namespace KS.Stability

/-- On every positive-gate slice of an actual macro window the shell
tail can use the same per-wing power, uniformly down to half amplitude. -/
theorem macro_flank_active_shell_power :
    ∀ᶠ V : ℝ in atTop,∀ {k h : ℝ},0<k → V^(1-1/1000000:ℝ)/32≤k^3 → 1≤h*V →
    let rad:=h*V*V^(1/12000:ℝ)
    36*V/(k*rad)≤36*V^(1-1/24000:ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop (by norm_num : (0:ℝ)<1-1/1000000)).eventually (eventually_ge_atTop (32:ℝ))] with V V1 big
  intro k h kp amp hV rad
  have vp:=zero_lt_one.trans_le V1
  have high : 1≤k:=by by_contra! less; nlinarith only [big,amp,pow_lt_pow_left₀ less kp.le (by decide : (3:ℕ)≠0)]
  have scale : V^(1/24000:ℝ)≤rad:=(Real.rpow_le_rpow_of_exponent_le V1 (by norm_num : (1/24000:ℝ)≤1/12000)).trans (le_mul_of_one_le_left (Real.rpow_nonneg vp.le _) hV)
  have rp:0<rad:=(Real.rpow_pos_of_pos vp _).trans_le scale
  have den:V^(1/24000:ℝ)≤k*rad:=scale.trans (le_mul_of_one_le_left rp.le high)
  apply (div_le_iff₀ (mul_pos kp rp)).mpr
  have e : V^(1-1/24000:ℝ)*V^(1/24000:ℝ)=V:=by rw [←Real.rpow_add vp];norm_num
  linarith only [mul_le_mul_of_nonneg_left den (Real.rpow_nonneg vp.le (1-1/24000:ℝ)),e]

/-- Sum the transport shell with the original count. The centered
squares and far-field residual are paid on each window separately. -/
theorem macro_flank_transport_window_sum {ι : Type*} (I : Finset ι)
    {V h B H P G : ℝ} (vp : 0<V) (hp : 0<h) (bp : 0≤B) (Hp : 0≤H) (pp : 0≤P)
    (Q cost : ι→ℝ) :
    let T:=h*V^(1/6000:ℝ)
    let rad:=h*V*V^(1/12000:ℝ)
    (I.card:ℝ)*(V^2*rad)≤G*T*V^(3-1/24000:ℝ) →
    (∀ i∈I,Q i≤H*T*rad*V^(2-2/24000:ℝ)) →
    (∀ i∈I,cost i≤P*(V/rad)*(Q i+B*T*rad*(V^(1-1/24000:ℝ))^2)) →
    (∑ i∈I,cost i)≤(G*P*(H+B))*T*V^(3-1/24000:ℝ) := by
  intro T rad start qcap charge
  have rp : 0<rad:=by dsimp only [rad];positivity
  have tp : 0<T:=by dsimp only [T];positivity
  have count:=(macro_flank_variance_sum I vp hp Hp Q start qcap).1
  have ex : (V^(1-1/24000:ℝ))^2=V^(2-2/24000:ℝ):=by rw [←Real.rpow_mul_natCast vp.le];congr 1;norm_num
  have each (i) (hi:i∈I) : cost i≤P*(H+B)*T*(V*V^(2-2/24000:ℝ)):=by
    apply (charge i hi).trans
    rw [ex]
    apply (mul_le_mul_of_nonneg_left (add_le_add (qcap i hi) (le_refl _)) (mul_nonneg pp (div_nonneg vp.le rp.le))).trans_eq
    field_simp
  have endp : V^(1/24000:ℝ)*(V*V^(2-2/24000:ℝ))=V^(3-1/24000:ℝ):=by
    conv_lhs => rhs;lhs;rw [←Real.rpow_one V]
    rw [←Real.rpow_add vp,←Real.rpow_add vp];congr 1;norm_num
  calc
    _ ≤ ∑ _i∈I,P*(H+B)*T*(V*V^(2-2/24000:ℝ)):=Finset.sum_le_sum each
    _ = (I.card:ℝ)*(P*(H+B)*T*(V*V^(2-2/24000:ℝ))):=by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right count (by positivity : 0≤P*(H+B)*T*(V*V^(2-2/24000:ℝ)))).trans_eq (by linear_combination G*P*(H+B)*T*endp)
end KS.Stability
