import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Real
namespace KS.Stability

/-- On the native fine grid the marked count has order V^u. A genuinely
captured fiber of size V^(u−θ) converts it into V^θ representatives.
The labels are thinned at an independently chosen stride power ν.
The fraction is O(V^(θ−ν)), so ν can be strictly between the depth
loss θ and the original bottom-grid exponent u. -/
theorem actual_deep_wing_native_coarse_clock_power {V h T L W K u θ ν ρ A m N B : ℝ}
    (V1 : 1≤V) (hp : 0<h) (Kp : 0<K) (Wp : 0≤W) (rp : 0≤ρ)
    (age : T=h*V^(2*u)) (long : T≤2*L)
    (num : N≤K*V^u) (width : W≤K*h*V^(1+u)) (offset : ρ*T≤K*h*V^(1+u))
    (fiber : V^ν/K≤m) (strong : V^(1-θ)/K≤A) (Bp : 0≤B)
    (bound : m*(A*B)≤N*(W+T*(W/L+ρ))) :
    B≤4*K^4*T*V^(θ-ν) := by
  have Vp := zero_lt_one.trans_le V1
  have Tp : 0<T := by rw [age]; exact mul_pos hp (rpow_pos_of_pos Vp _)
  have Lp : 0<L := by linarith only [Tp,long]
  have front : T/L≤2 := (div_le_iff₀ Lp).mpr long
  have prod : T*(W/L)≤2*W := by
    calc
      _ = (T/L)*W := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right front Wp
  have raw : W+T*(W/L+ρ)≤4*K*h*V^(1+u) := by
    linarith only [prod,width,offset]
  have Fp : 0<V^ν/K := div_pos (rpow_pos_of_pos Vp _) Kp
  have Ap : 0<V^(1-θ)/K := div_pos (rpow_pos_of_pos Vp _) Kp
  have compare := mul_le_mul fiber strong Ap.le (Fp.le.trans fiber)
  have original : (m*A)*B ≤ N*(W+T*(W/L+ρ)) := by simpa only [mul_assoc] using bound
  have rate := (mul_le_mul_of_nonneg_right compare Bp).trans
    (original.trans
      ((mul_le_mul_of_nonneg_right num (by positivity)).trans
        (mul_le_mul_of_nonneg_left raw (by positivity))))
  have equality :
      (V^ν/K*(V^(1-θ)/K))*(4*K^4*T*V^(θ-ν))=
        (K*V^u)*(4*K*h*V^(1+u)) := by
    rw [age]
    have power : V^ν*V^(1-θ)*V^(2*u)*V^(θ-ν)=V^u*V^(1+u) := by
      rw [←rpow_add Vp,←rpow_add Vp,←rpow_add Vp,←rpow_add Vp]
      congr 1
      ring
    calc
      _ = (4*K^2*h)*(V^ν*V^(1-θ)*V^(2*u)*V^(θ-ν)) := by
        field_simp [Kp.ne']
      _ = _ := by rw [power]; ring
  exact le_of_mul_le_mul_left (rate.trans_eq equality.symm) (mul_pos Fp Ap)

end KS.Stability
