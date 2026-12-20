import KS.Stability.Ritz.ProjectorPrimitive
open MeasureTheory Set
namespace KS.Stability
/-- Exact error price for the omitted rank and scalar entries. Both
row evaluations use the same test, and the denominator uses its measured
strict positive lower bound after truncation. -/
theorem shock_ritz_rank_perturbation {u v c d cmin b e ec n:ℝ}
    (cp:0<cmin) (ct:cmin≤c) (dp:0<d) (bp:0≤b) (ep:0≤e) (ecp:0≤ec) (np:0≤n)
    (diff:|u-v|≤e*n) (ref:|v|≤b*n) (scalar:|c-d|≤ec) :
    |u^2/c-v^2/d|≤(e*(2*b+e)/cmin+b^2*ec/(cmin*d))*n^2:=by
  have cpos:=cp.trans_le ct
  have ucap : |u|≤(b+e)*n:=by
    calc |u|=|(u-v)+v|:=by ring_nf
         _ ≤ |u-v|+|v|:=abs_add_le _ _
         _ ≤ _ :=(add_le_add diff ref).trans_eq (by ring)
  have both : |u+v|≤(2*b+e)*n:=(abs_add_le _ _).trans ((add_le_add ucap ref).trans_eq (by ring))
  have sq : |u^2-v^2|≤e*(2*b+e)*n^2:=by
    rw [sq_sub_sq,abs_mul]
    exact (mul_le_mul both diff (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have vsq : |v^2|≤b^2*n^2:=by
    simpa only [abs_of_nonneg (sq_nonneg v),sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) ref 2
  have I : |(u^2-v^2)/c|≤e*(2*b+e)*n^2/cmin:=by
    rw [abs_div,abs_of_pos cpos]
    exact (div_le_div_of_nonneg_right sq cpos.le).trans (div_le_div_of_nonneg_left (by positivity) cp ct)
  have J : |v^2*(d-c)/(c*d)|≤(b^2*n^2)*ec/(cmin*d):=by
    rw [abs_div,abs_mul,abs_of_pos (mul_pos cpos dp),abs_sub_comm d c]
    exact (div_le_div_of_nonneg_right (mul_le_mul vsq scalar (abs_nonneg _) (by positivity)) (mul_pos cpos dp).le).trans
      (div_le_div_of_nonneg_left (by positivity) (mul_pos cp dp) (mul_le_mul_of_nonneg_right ct dp.le))
  rw [show u^2/c-v^2/d=(u^2-v^2)/c+v^2*(d-c)/(c*d) by field_simp;ring]
  exact (abs_add_le _ _).trans ((add_le_add I J).trans_eq (by ring))
end KS.Stability
