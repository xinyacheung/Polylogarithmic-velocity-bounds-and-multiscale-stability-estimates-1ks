import KS.Stability.JointWalls.RelativeTestFlux
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The signed smaller amplitude, continuous even where both entries vanish. -/
noncomputable def jointWallNodalClip (u v : ℝ) : ℝ := (|u+v|-|u-v|)/2

theorem joint_wall_nodal_clip_sq (u v : ℝ) :
    (jointWallNodalClip u v)^2=min (u^2) (v^2) := by
  unfold jointWallNodalClip
  rcases le_total 0 (u+v) with hp|hp <;> rcases le_total 0 (u-v) with hm|hm
  · rw [abs_of_nonneg hp,abs_of_nonneg hm,min_eq_right (by nlinarith only [mul_nonneg hp hm])]
    ring
  · rw [abs_of_nonneg hp,abs_of_nonpos hm,min_eq_left (by nlinarith only [mul_nonpos_of_nonneg_of_nonpos hp hm])]
    ring
  · rw [abs_of_nonpos hp,abs_of_nonneg hm,min_eq_left (by nlinarith only [mul_nonpos_of_nonpos_of_nonneg hp hm])]
    ring
  · rw [abs_of_nonpos hp,abs_of_nonpos hm,min_eq_right (by nlinarith only [mul_nonneg_of_nonpos_of_nonpos hp hm])]
    ring

theorem joint_wall_nodal_clip_sign (u v : ℝ) :
    let d:=jointWallNodalClip u v
    (0≤d → 0≤u*v) ∧ (d≤0 → u*v≤0) := by
  intro d
  have H : d*(|u+v|+|u-v|)=2*u*v:=by
    dsimp only [d,jointWallNodalClip]
    calc
      _=(|u+v|^2-|u-v|^2)/2:=by ring
      _=_:=by rw [sq_abs,sq_abs];ring
  have p:=add_nonneg (abs_nonneg (u+v)) (abs_nonneg (u-v))
  constructor
  · intro hd
    linarith only [H,mul_nonneg hd p]
  · intro hd
    linarith only [H,mul_nonpos_of_nonpos_of_nonneg hd p]

theorem joint_wall_nodal_clip_ac {y v : ℝ→ℝ} {a b ℓ : ℝ}
    (hy : AbsolutelyContinuousOnInterval y a b) (hv : AbsolutelyContinuousOnInterval v a b) :
    let d:=fun x=>jointWallNodalClip (y x) (ℓ*v x)
    AbsolutelyContinuousOnInterval (fun x=>(d x)^2) a b ∧
    AbsolutelyContinuousOnInterval (fun x=>d x*|d x|) a b := by
  intro d
  have lip : LipschitzWith 1 (fun t : ℝ=>|t|):=LipschitzWith.mk_one (fun x y=>by
    simpa only [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y)
  have ab {f : ℝ→ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
      AbsolutelyContinuousOnInterval (fun x=>|f x|) a b:=lip.comp_absolutelyContinuousOnInterval hf
  have S:=ab (hy.fun_add (hv.const_mul ℓ))
  have D:=ab (hy.fun_sub (hv.const_mul ℓ))
  have cd : AbsolutelyContinuousOnInterval d a b:=by
    convert (S.fun_sub D).const_mul (1/2:ℝ) using 1
    funext x
    dsimp only [d,jointWallNodalClip]
    ring
  exact ⟨by simpa only [pow_two] using cd.fun_mul cd,cd.fun_mul (ab cd)⟩
end KS.Stability