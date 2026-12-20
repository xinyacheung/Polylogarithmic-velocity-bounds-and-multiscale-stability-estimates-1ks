import KS.Stability.Reverse.JointLocalPhaseMargin
import KS.Stability.Reverse.JointLocalShortFootPowers
open Set Filter
namespace KS.Stability

/-- Uniform margins for fitting a fixed normalized profile by its measured
amplitude on an isolated macro-grid strip. All constants are chosen before
the actual amplitude, profile, cutoff and time. -/
theorem reverse_joint_local_phase_powers {κ θ j B J Z I : ℝ} (hk : 0<κ)
    (_θp : 0≤θ) (ht : 2*θ<κ/12000) (hj : j>(211/200:ℝ)*κ)
    (Bn : 0≤B) (_Jn : 0≤J) (_Zn : 0≤Z) (_In : 0≤I) :
    ∀ᶠ V : ℝ in atTop,
    let h := (V^(-(1/3:ℝ)))^4*V^j
    let rad := h*V*V^(κ/6000)
    ∀ a K : ℝ,V^(1-2*θ)/2≤a → K≤V^(1-κ/12000) →
      let k := a^(1/3:ℝ)
      K+(V*h*K)*(B/rad)≤a/4 ∧
        16*(8+J)*h*V^2≤a*rad ∧ 8*(5+Z)*I*V≤a*k*rad := by
  let u := κ/6000
  let e := 1-2*θ
  let q := e/3-κ/6000
  let H := -(4/3:ℝ)+j
  have U : 1<e+u := by dsimp only [e,u]; linarith only [hk,ht]
  have F : 1<e+q+(H+1+u) := by dsimp only [e,q,H,u]; linarith only [hk,ht,hj]
  have E : 1-κ/12000<e := by dsimp only [e]; linarith only [ht]
  have Q : 3*q<e := by dsimp only [q]; linarith only [hk]
  have absorb (x y C : ℝ) (xy : x<y) : ∀ᶠ V : ℝ in atTop,C*V^x≤V^y := by
    filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_rpow_atTop (sub_pos.mpr xy)).eventually (eventually_ge_atTop C)] with V vp big
    have H := mul_le_mul_of_nonneg_right big (Real.rpow_nonneg vp.le x)
    rwa [←Real.rpow_add vp,sub_add_cancel] at H
  filter_upwards [eventually_ge_atTop (1:ℝ),absorb _ _ (8*(1+B)) E,absorb _ _ (32*(8+J)) U,
    absorb _ _ (16*(5+Z)*I) F,absorb _ _ 2 Q] with V V1 slope edge wave scale
  intro h rad a K low spread k
  have vp := zero_lt_one.trans_le V1
  have ar : 0<a := (half_pos (Real.rpow_pos_of_pos vp _)).trans_le low
  have rp : 0<rad := by dsimp only [rad,h]; positivity
  have hp : 0<h := by dsimp only [h]; positivity
  have u1 : 1≤V^u := Real.one_le_rpow V1 (by dsimp only [u]; positivity)
  have he : h=V^H := by
    dsimp only [h,H]; rw [←Real.rpow_natCast _ 4,←Real.rpow_mul vp.le,←Real.rpow_add vp]; congr 1; norm_num
  have re : rad=V^(H+1+u) := by
    dsimp only [rad]; rw [he,Real.rpow_add vp (H+1) u,Real.rpow_add vp H 1,Real.rpow_one]
  have volume : h*V≤rad := by dsimp only [rad]; nlinarith only [mul_le_mul_of_nonneg_left u1 (mul_nonneg hp.le vp.le)]
  have kz : V^q≤k := by
    have pre : V^(3*q)≤a := by change V^e/2≤a at low; linarith only [scale,low]
    have bind := Real.rpow_le_rpow (Real.rpow_nonneg vp.le _) pre (show 0≤(1/3:ℝ) by norm_num)
    rw [←Real.rpow_mul vp.le,show 3*q*(1/3)=q by ring] at bind
    exact bind
  rw [Real.rpow_one] at edge wave
  rw [Real.rpow_add vp e u] at edge
  rw [Real.rpow_add vp (e+q) (H+1+u),Real.rpow_add vp e q,←re] at wave
  change V^e/2≤a at low
  refine ⟨?_,?_,?_⟩
  · have c : V*h*K*(B/rad)≤B*V^(1-κ/12000) := by
      rw [←mul_div_assoc]; apply (div_le_iff₀ rp).mpr
      nlinarith only [mul_le_mul_of_nonneg_right spread (mul_nonneg (mul_nonneg vp.le hp.le) Bn),
        mul_le_mul_of_nonneg_right volume (mul_nonneg Bn (Real.rpow_nonneg vp.le (1-κ/12000)))]
    nlinarith only [c,spread,slope,low]
  · change 16*(8+J)*h*V^2≤a*(h*V*V^u)
    nlinarith only [mul_le_mul_of_nonneg_right edge (mul_nonneg hp.le vp.le),
      mul_le_mul_of_nonneg_right low (mul_nonneg (mul_nonneg hp.le vp.le) (Real.rpow_nonneg vp.le u))]
  · have prod := mul_le_mul low kz (Real.rpow_nonneg vp.le q) ar.le
    nlinarith only [wave,mul_le_mul_of_nonneg_right prod rp.le]

end KS.Stability
