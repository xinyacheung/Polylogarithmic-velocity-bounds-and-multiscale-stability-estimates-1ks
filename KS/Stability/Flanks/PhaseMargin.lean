import KS.Stability.Flanks.WingVariancePower
open Set Filter MeasureTheory
namespace KS.Stability

/-- On a genuinely active time slice the two sampled plateaus determine
opposite slopes. The linear comparison wins before phase displacement
rad/2, with constants selected before the receiver. -/
theorem macro_flank_phase_margin {Z J I K : ℝ} (zp : 0≤Z) (jp : 0≤J)
    (ip : 0≤I) (kp : 0≤K) :
    ∀ᶠ V : ℝ in atTop,∀ {h A k : ℝ},0<h → 1≤h*V → 0<k → k^3=A → A≤V →
    V^(1-1/1000000:ℝ)/32≤A →
    let rad:=h*V*V^(1/12000:ℝ)
    let S:=2*V^(1-1/24000:ℝ)
    let D:=2*h*S*(V+V)
    let c:=16*h*V
    let g:=A/2
    let C:=A*(4*V+A*(Z+1))*k⁻¹*I
    let E:=(2*V+g)*c+D*K
    2*S+D*rad⁻¹*J≤A/2 ∧ 2*C<4*A*(g*(rad/2)-E) := by
  let θ:ℝ:=1/1000000
  let u:ℝ:=1/24000
  let L:=2*(5+Z)*I+4*(40+8*K)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num [θ] : 0<1-θ)).eventually (eventually_ge_atTop (32:ℝ)),
    (tendsto_rpow_atTop (by norm_num [θ,u] : 0<u-θ)).eventually (eventually_ge_atTop (64*(4+8*J))),
    (tendsto_rpow_atTop (by norm_num [θ,u] : 0<2*u-θ)).eventually (eventually_gt_atTop (32*L))]
    with V V1 big slopes room
  intro h A k hp hV kpos amp top minA rad S D c g C E
  have vp:=zero_lt_one.trans_le V1
  let e:=V^(1-u)
  have ep : 0<e:=Real.rpow_pos_of_pos vp _
  have f1 : 1≤A:=by change 32≤V^(1-1/1000000:ℝ) at big;linarith only [big,minA]
  have k1 : 1≤k:=by by_contra! h;have H:=pow_lt_one₀ kpos.le h (by decide : (3:ℕ)≠0);linarith only [amp,f1,H]
  have du : (1/12000:ℝ)=2*u:=by norm_num [u]
  have large : h*V≤rad:=le_mul_of_one_le_right (mul_pos hp vp).le (Real.one_le_rpow V1 (by norm_num))
  have radp : 0<rad:=(mul_pos hp vp).trans_le large
  have Dsmall : D*rad⁻¹≤8*e:=by
    rw [←div_eq_mul_inv];apply (div_le_iff₀ radp).mpr
    change 2*h*(2*e)*(V+V)≤8*e*rad
    linarith only [mul_le_mul_of_nonneg_left large ep.le]
  have sx : V^(u-θ)*e=V^(1-θ):=by dsimp only [e];rw [←Real.rpow_add vp];congr 1;ring
  have enough:=mul_le_mul_of_nonneg_right slopes ep.le
  rw [sx] at enough
  change V^(1-θ)/32≤A at minA
  constructor
  · change 2*(2*e)+D*rad⁻¹*J≤A/2
    have a1:=(div_le_iff₀ (by norm_num : (0:ℝ)<32)).mp minA
    have a2 : (4+8*J)*e≤A/2:=(le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by linarith only [enough,a1])
    exact (show 2*(2*e)+D*rad⁻¹*J≤(4+8*J)*e by linarith only [mul_le_mul_of_nonneg_right Dsmall jp]).trans a2
  have eV : e≤V:=(Real.rpow_le_rpow_of_exponent_le V1 (by norm_num [u] : 1-u≤1)).trans_eq (Real.rpow_one _)
  let H:=h*V*V
  have H0 : 0<H:=mul_pos (mul_pos hp vp) vp
  have Dcap : D≤8*H:=by
    change 2*h*(2*e)*(V+V)≤8*(h*V*V)
    linarith only [mul_le_mul_of_nonneg_left eV (mul_pos hp vp).le]
  have Ecap : E≤(40+8*K)*H:=by
    dsimp only [E,g,c,H]
    linarith only [mul_le_mul_of_nonneg_right Dcap kp,mul_le_mul_of_nonneg_right top (mul_pos hp vp).le,
      show D*K≤8*(h*V*V)*K from mul_le_mul_of_nonneg_right Dcap kp]
  have vin : V≤H:=by dsimp only [H];linarith only [mul_le_mul_of_nonneg_right hV vp.le]
  have geom : V^(1-θ)*V^(2*u)=V*V^(2*u-θ):=by
    conv_rhs => lhs;rw [←Real.rpow_one V]
    rw [←Real.rpow_add vp,←Real.rpow_add vp];congr 1;ring
  have stretch : L*H<A*rad:=by
    have rhs:=mul_le_mul_of_nonneg_right minA (mul_nonneg (mul_pos hp vp).le (Real.rpow_nonneg vp.le (2*u)))
    have eq : V^(1-θ)/32*(h*V*V^(2*u))=H*V^(2*u-θ)/32:=by dsimp only [H];linear_combination h*V/32*geom
    rw [eq] at rhs
    dsimp only [rad];rw [du]
    apply lt_of_lt_of_le _ rhs
    apply (lt_div_iff₀ (by norm_num : (0:ℝ)<32)).mpr
    linarith only [mul_lt_mul_of_pos_left room H0]
  have coeff : 4*V+A*(Z+1)≤(5+Z)*V:=by linarith only [mul_le_mul_of_nonneg_right top (by positivity : 0≤Z+1)]
  have non : 0≤4*V+A*(Z+1):=by positivity
  have Ccap : (4*V+A*(Z+1))*k⁻¹*I≤(5+Z)*I*H:=by
    have Hk:=mul_le_of_le_one_right non (inv_le_one_of_one_le₀ k1)
    have M:=(Hk.trans coeff).trans (mul_le_mul_of_nonneg_left vin (by positivity))
    exact (mul_le_mul_of_nonneg_right M ip).trans_eq (by ring)
  have Apos:=zero_lt_one.trans_le f1
  have step : 2*((4*V+A*(Z+1))*k⁻¹*I)<A*rad-4*E:=by
    dsimp only [L] at stretch
    linarith only [stretch,Ecap,Ccap]
  change 2*(A*(4*V+A*(Z+1))*k⁻¹*I)<4*A*((A/2)*(rad/2)-E)
  linarith only [mul_lt_mul_of_pos_left step Apos]
end KS.Stability
