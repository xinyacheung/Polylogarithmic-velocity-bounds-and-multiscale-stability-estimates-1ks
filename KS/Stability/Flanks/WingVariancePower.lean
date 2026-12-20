import KS.Stability.Flanks.StartupPower
open Set Filter MeasureTheory
namespace KS.Stability

/-- Uniform power bound for the complete moving-platform variance
price at the scheduled physical scales, including its initial gap,
temporal transport and the contact error. -/
theorem macro_flank_wing_variance_power {V h B len E S₁ S₃ : ℝ} (V1 : 1≤V)
    (hp : 0<h) (hV : 1≤h*V) (b1 : 1≤B) (nz : 0≤len)
    (err : E≤B*V^(2-1/1000:ℝ)) (j1 : S₁≤B) (j3 : S₃≤B) :
    let T:=h*V^(1/6000:ℝ)
    let rad:=h*V*V^(1/12000:ℝ)
    let W:=3*rad/5
    let S:=2*V^(1-1/24000:ℝ)
    let D:=2*h*S*(V+V)
    len≤T →
    4*(D*(4*W))+len*(4*((V+V)*(S₁+S₃)+(E+S^2/2)*(4*W)+D*(V+V)*S₁)+2*S^2*(4*W))
       ≤512*B*T*rad*V^(2-2/24000:ℝ) := by
  intro T rad W S D dur
  have vp:=zero_lt_one.trans_le V1
  let e:=V^(1-1/24000:ℝ)
  let u:=V^(1/24000:ℝ)
  have ep : 0<e:=Real.rpow_pos_of_pos vp _
  have u1 : 1≤u:=Real.one_le_rpow V1 (by norm_num)
  have vu : e*u=V:=by dsimp only [e,u];rw [←Real.rpow_add vp];norm_num
  have power : e^2=V^(2-2/24000:ℝ):=by
    dsimp only [e];rw [←Real.rpow_natCast _ 2,←Real.rpow_mul vp.le];norm_num
  have u2 : u^2=V^(1/12000:ℝ):=by dsimp only [u];rw [←Real.rpow_natCast _ 2,←Real.rpow_mul vp.le];norm_num
  have u4 : u^4=V^(1/6000:ℝ):=by dsimp only [u];rw [←Real.rpow_natCast _ 4,←Real.rpow_mul vp.le];norm_num
  have r1 : 1≤rad:=one_le_mul_of_one_le_of_one_le hV (Real.one_le_rpow V1 (by norm_num))
  have pos:=zero_lt_one.trans_le r1
  have w0 : 0≤W:=by dsimp only [W];positivity
  have wr : W≤rad:=by dsimp only [W];linarith
  have vE : V≤e^2:=by
    rw [power];calc
      V = V^(1:ℝ) := (Real.rpow_one V).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le V1 (by norm_num)
  have p:=zero_le_one.trans b1
  have ev : E≤B*e^2:=err.trans (mul_le_mul_of_nonneg_left (by rw [power];exact Real.rpow_le_rpow_of_exponent_le V1 (by norm_num)) p)
  have rs : V≤rad*e^2:=vE.trans (le_mul_of_one_le_left (sq_nonneg e) r1)
  have uq : u≤u^2:=by nlinarith only [sq_nonneg (u-1),u1]
  have uu : u≤u^4:=by nlinarith only [uq,(one_le_pow₀ u1 : 1≤u^2),sq_nonneg (u^2-1)]
  have td : D≤8*T*e^2:=by
    change 2*h*(2*e)*(V+V)≤8*(h*V^(1/6000:ℝ))*e^2
    rw [←u4,←vu]
    nlinarith only [mul_le_mul_of_nonneg_left uu (mul_nonneg hp.le (sq_nonneg e))]
  have rv : D*(V+V)≤16*(rad*e^2):=by
    change 2*h*(2*e)*(V+V)*(V+V)≤16*(h*V*V^(1/12000:ℝ)*e^2)
    rw [←u2,←vu]
    nlinarith only [mul_le_mul_of_nonneg_left uq (show 0≤h*(e*u)*e^2 by positivity)]
  have dp : 0≤D:=by dsimp only [D,S];positivity
  have sp : S^2=4*e^2:=by change (2*e)^2=4*e^2;ring
  have a:=(mul_le_mul_of_nonneg_left (add_le_add j1 j3) (show 0≤V+V by positivity)).trans_eq (by ring : (V+V)*(B+B)=4*B*V)
  have c:=(mul_le_mul_of_nonneg_right (show E+S^2/2≤(B+2)*e^2 by rw [sp];linarith only [ev]) (show 0≤4*W by positivity)).trans
    (mul_le_mul_of_nonneg_left (show 4*W≤4*rad by linarith only [wr]) (by positivity))
  have d:=(mul_le_mul_of_nonneg_left j1 (show 0≤D*(V+V) by positivity)).trans (mul_le_mul_of_nonneg_right rv p)
  have f:=mul_le_mul_of_nonneg_right wr (show 0≤e^2 by positivity)
  have br:=mul_le_mul_of_nonneg_left b1 (show 0≤rad*e^2 by positivity)
  have av:=a.trans (mul_le_mul_of_nonneg_left rs (show 0≤4*B by positivity))
  have rate : 4*((V+V)*(S₁+S₃)+(E+S^2/2)*(4*W)+D*(V+V)*S₁)+2*S^2*(4*W) ≤256*B*rad*e^2:=by
    linarith only [av,c,d,f,br,show 0≤B*rad*e^2 by positivity,show 2*S^2*(4*W)=32*(W*e^2) by rw [sp];ring]
  have init:=(mul_le_mul_of_nonneg_right td w0).trans (mul_le_mul_of_nonneg_left wr (show 0≤8*T*e^2 by dsimp only [T];positivity))
  have bp:=mul_le_mul_of_nonneg_left br (show 0≤T by dsimp only [T];positivity)
  have tail:=(mul_le_mul_of_nonneg_left rate nz).trans (mul_le_mul_of_nonneg_right dur (by positivity))
  rw [←power];linarith only [init,bp,tail,show 0≤B*T*rad*e^2 by dsimp only [T];positivity]
end KS.Stability
