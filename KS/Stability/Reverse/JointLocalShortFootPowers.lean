import KS.Stability.FiniteIntervals.HLChildAmbientPowers
open Set Filter
namespace KS.Stability

/-- With the actual short physical age the smaller footprint still has
four natural time steps and eight radii strictly inside the same tube. -/
theorem reverse_joint_local_short_foot_powers {κ j : ℝ} (hk : 0<κ)
    (h1 : κ≤1) (hj : (211/200:ℝ)*κ<j) :
    ∀ᶠ V : ℝ in atTop,
    let r := V^(-(1/3:ℝ))
    let h := r^4*V^j
    let M := (r^3)⁻¹
    let σ := V^(-κ)
    let v := V^(1-κ/1000)
    let rc := v^(-1/3:ℝ)
    1≤V ∧ M=V ∧ 1≤v ∧ 0<h ∧ 0≤σ ∧ σ≤1 ∧ 4*rc^4≤h*σ/16 ∧ 8*rc≤h*M*σ/16 := by
  let k := 1-κ/1000
  have tgap : k*(-1/3)*4 < (-1/3:ℝ)*4+j-κ := by dsimp only [k]; linarith only [hj,hk]
  have xgap : k*(-1/3)<(-1/3:ℝ)*4+j+1-κ := by dsimp only [k]; linarith only [hj,hk]
  have absorb (a b C : ℝ) (ab : a<b) : ∀ᶠ V : ℝ in atTop,C*V^a≤V^b := by
    filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_rpow_atTop (sub_pos.mpr ab)).eventually (eventually_ge_atTop C)] with V vp big
    have H := mul_le_mul_of_nonneg_right big (Real.rpow_nonneg vp.le a)
    rwa [←Real.rpow_add vp,sub_add_cancel] at H
  filter_upwards [eventually_ge_atTop (1:ℝ),absorb _ _ 64 tgap,absorb _ _ 128 xgap] with V V1 tfee xfee
  intro r h M σ v rc
  have vp := zero_lt_one.trans_le V1
  have v1 : 1≤v := Real.one_le_rpow V1 (by linarith only [h1])
  have vv := zero_lt_one.trans_le v1
  have m : M=V := by
    dsimp only [M,r]; rw [←Real.rpow_natCast (V^(-(1/3:ℝ))) 3,←Real.rpow_mul vp.le]; norm_num; rw [Real.rpow_neg_one,inv_inv]
  have c1 : rc=V^(k*(-1/3)) := by dsimp only [rc,v,k]; rw [←Real.rpow_mul vp.le]
  have c4 : rc^4=V^(k*(-1/3)*4) := by rw [c1,←Real.rpow_natCast _ 4,←Real.rpow_mul vp.le]; norm_num
  have hs : h*σ=V^((-1/3:ℝ)*4+j-κ) := by
    dsimp only [h,r,σ]; rw [←Real.rpow_natCast _ 4,←Real.rpow_mul vp.le,←Real.rpow_add vp,←Real.rpow_add vp]
    congr 1; norm_num; ring
  have hsx : h*M*σ=V^((-1/3:ℝ)*4+j+1-κ) := by
    rw [m,show h*V*σ=(h*σ)*V by ring,hs]
    nth_rw 2 [←Real.rpow_one V]
    rw [←Real.rpow_add vp]; congr 1; ring
  refine ⟨V1,m,v1,by dsimp only [h,r]; positivity,Real.rpow_nonneg vp.le _,
    Real.rpow_le_one_of_one_le_of_nonpos V1 (neg_nonpos.mpr hk.le),?_,?_⟩
  · rw [c4,hs]; linarith only [tfee]
  · rw [c1,hsx]; linarith only [xfee]

end KS.Stability
