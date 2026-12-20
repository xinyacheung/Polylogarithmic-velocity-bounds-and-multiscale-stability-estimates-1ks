import KS.Stability.JointWalls.RiseCurvaturePrice
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Pointwise compression is controlled by background dissipation in a
one-sided physical interval with prescribed radius. The estimate can be
integrated against the canonical test without counting the width of the receiver. -/
theorem joint_wall_localized_compression (U : ℝ→ℝ) {x p V η : ℝ}
    (smooth : ContDiff ℝ 2 U) (vp : 0<V) (ep : 0<η)
    (boundOn : ∀ z∈Icc x (x+4*V/η),|U z-p|≤V) :
    deriv U x≤η+(16*V/η^2)*(∫ z in x..x+4*V/η,(deriv (deriv U) z)^2) := by
  let m:=deriv U x
  let h:=4*V/η
  let J:=deriv (deriv U)
  have cj : Continuous J:=smooth.deriv'.continuous_deriv_one
  have hp : 0<h:=div_pos (mul_pos (by norm_num) vp) ep
  have dis : 0≤∫ z in x..x+h,(J z)^2:=intervalIntegral.integral_nonneg (le_add_of_nonneg_right hp.le)
    (fun _ _=>sq_nonneg _)
  have cost : 0≤16*V/η^2:=by positivity
  change m≤η+(16*V/η^2)*(∫ z in x..x+h,(J z)^2)
  by_cases high : m≤η
  · exact high.trans (le_add_of_nonneg_right (mul_nonneg cost dis))
  have em : η<m:=lt_of_not_ge high
  have mp:=ep.trans em
  let l:=4*V/m
  have lp : 0<l:=div_pos (mul_pos (by norm_num) vp) mp
  have less : l≤h:=div_le_div_of_nonneg_left (by positivity) ep em.le
  have left:=boundOn x ⟨le_rfl,le_add_of_nonneg_right hp.le⟩
  have right:=boundOn (x+l) ⟨le_add_of_nonneg_right lp.le,add_le_add le_rfl less⟩
  have balance : m*l=4*V:=by dsimp only [l];field_simp
  have ends : U (x+l)-U x≤m*l/2:=by linarith only [(abs_le.mp left).1,(abs_le.mp right).2,balance]
  have pay:=joint_wall_rise_curvature_price U smooth lp mp.le (le_refl m) ends
  have cmp : (∫ z in x..x+l,(J z)^2)≤∫ z in x..x+h,(J z)^2:=intervalIntegral.integral_mono_interval (μ:=volume) (f:=fun z=>(J z)^2) le_rfl (le_add_of_nonneg_right lp.le)
    (add_le_add le_rfl less) (.of_forall fun _=>sq_nonneg _) ((cj.pow 2).intervalIntegrable ..)
  have eqn : m^2/(4*l)=m^3/(16*V):=by dsimp only [l];field_simp;ring
  rw [eqn] at pay
  have cube:=(div_le_iff₀ (by positivity : 0<16*V)).mp (pay.trans cmp)
  have eqn' : (16*V/η^2)*(∫ z in x..x+h,(J z)^2)=((∫ z in x..x+h,(J z)^2)*(16*V))/η^2:=by ring
  rw [eqn']
  apply (le_add_of_nonneg_left ep.le).trans' 
  apply (le_div_iff₀ (sq_pos_of_pos ep)).mpr
  exact (by nlinarith only [mul_nonneg mp.le (sub_nonneg.mpr (sq_le_sq' (by linarith only [ep,mp]) em.le))] : m*η^2≤m^3).trans cube
end KS.Stability