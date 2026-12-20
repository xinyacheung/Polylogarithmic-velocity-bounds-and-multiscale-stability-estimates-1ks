import KS.Stability.Ritz.BinnedRates
import KS.Stability.Ritz.ShiftedMoments
open Complex Set MeasureTheory
namespace KS.Stability
theorem ritz_bin_rate_real (z : ℂ) {n k : ℕ} (hk : k≤n) :
    (ritzRate z n k).re=n*z.re := by
  simp [ritzRate,Complex.mul_re,Nat.cast_sub hk];ring
theorem ritz_bin_rate_norm (z : ℂ) {n k : ℕ} (hk : k≤n) (cap : ‖z‖≤101/100) :
    ‖ritzRate z n k‖≤(101/100:ℝ)*n := by
  apply (norm_add_le ..).trans
  simp only [norm_mul,Complex.norm_natCast,norm_star]
  have F:=add_le_add (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg k : (0:ℝ)≤k))
    (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (n-k) : (0:ℝ)≤(n-k:ℕ)))
  rw [Nat.cast_sub hk] at F ⊢;linarith
theorem ritz_tail_mode {z : ℂ} (zp : 0<z.re) {n k : ℕ} (hn : 0<n) (hk : k≤n) (a : ℂ) (j : ℕ) (x : ℝ) :
    (∫ y in Ioi x,((y-x:ℝ):ℂ)^j*(a*Complex.exp (-ritzRate z n k*y)))=
    (a*(j.factorial:ℂ)/ritzRate z n k^(j+1))*Complex.exp (-ritzRate z n k*x) := by
  let b:=ritzRate z n k
  have bp : 0<b.re := by rw [ritz_bin_rate_real _ hk];positivity
  have E (y : ℝ) : ((y-x:ℝ):ℂ)^j*(a*Complex.exp (-b*y))=a*(((y-x:ℝ):ℂ)^j*Complex.exp (-b*y)) := by ring
  change (∫ y in Ioi x,((y-x:ℝ):ℂ)^j*(a*Complex.exp (-b*y)))=_
  simp_rw [E];rw [integral_const_mul,ritz_shifted_moment bp];dsimp only [b];ring
theorem ritz_shifted_integrable {b : ℂ} (hb : 0<b.re) (x : ℝ) (j : ℕ) :
    IntegrableOn (fun y : ℝ=>((y-x:ℝ):ℂ)^j*Complex.exp (-b*y)) (Ioi x) := by
  let f:=fun t : ℝ=>t+x
  have P : MeasurePreserving f volume volume := measurePreserving_add_right volume x
  have M : MeasurableEmbedding f := (Homeomorph.addRight x).measurableEmbedding
  have E : f ⁻¹' Ioi x=Ioi 0 := by ext t;simp [f]
  rw [←P.integrableOn_comp_preimage M,E]
  have I : IntegrableOn (fun t=>Complex.exp (-b*x)*ritzLaplace b j t) (Ioi (0:ℝ)) volume:=(ritz_laplace_integrable hb j).const_mul _
  apply I.congr_fun _ measurableSet_Ioi
  intro y _;dsimp [f,ritzLaplace];push_cast;rw [mul_add,Complex.exp_add];ring
/-- The interval-Taylor proof uses unit time. This is its exact physical
cell moment on the 1/128 Galerkin mesh. -/
theorem ritz_physical_cell_moment (b:ℂ) (j:ℕ) :
    (∫ t:ℝ in 0..1,(t:ℂ)^j*Complex.exp ((-b/128)*t))/128^(j+1)=
      ∫ x:ℝ in 0..(1/128:ℝ),(x:ℂ)^j*Complex.exp (-b*x):=by
  let f:=fun x:ℝ=>(x:ℂ)^j*Complex.exp (-b*x)
  let A:=∫ t:ℝ in 0..1,(t:ℂ)^j*Complex.exp ((-b/128)*t)
  have changeVar:=intervalIntegral.integral_comp_div (f:=f) (a:=0) (b:=1) (c:=128) (by norm_num)
  have eq (t:ℝ) : f (t/128)=(1/(128:ℂ)^j)*((t:ℂ)^j*Complex.exp ((-b/128)*t)):=by
    dsimp only [f];push_cast;rw [div_pow]
    rw [show -b*((t:ℂ)/128)=(-b/128)*t by ring];ring
  simp_rw [eq] at changeVar
  rw [intervalIntegral.integral_const_mul,zero_div,Complex.real_smul] at changeVar
  change _=(128:ℂ)*(∫ x in (0:ℝ)..1/128,f x) at changeVar
  calc A/128^(j+1)=(1/(128:ℂ)^j*A)/128:=by rw [pow_succ];ring
       _ = _ := by rw [changeVar];ring
/-- The factor propagated by the readout is the physical oscillation at
the left endpoint for every integer index. -/
theorem ritz_physical_cell_phase (z:ℂ) {n k:ℕ} (hk:k≤n) (zp:0≤z.re) :
    let b:=ritzRate z n k
    ‖Complex.exp (-b/128)‖≤1 ∧ ∀ i:ℕ,(Complex.exp (-b/128))^i=Complex.exp (-b*((i:ℂ)/128)):=by
  intro b
  constructor
  · rw [Complex.norm_exp,Real.exp_le_one_iff]
    have p : 0≤b.re:=by dsimp only [b];rw [ritz_bin_rate_real _ hk];positivity
    have e : -b/128=(-b)*(128⁻¹:ℝ):=by push_cast;ring
    rw [e];simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero];exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p) (by positivity)
  · intro i;rw [←Complex.exp_nat_mul];congr 1;ring
/-- Factoring the same oscillation out of each physical cell integral
gives the four complex channels used by the integer readout. -/
theorem ritz_physical_channel_integrals (b T0 T1 w:ℂ) (a:ℝ) :
    let M:=fun j:ℕ=>∫ t:ℝ in 0..(1/128:ℝ),(t:ℂ)^j*Complex.exp (-b*t)
    let e:=Complex.exp (-b*a)
    let osc:=fun t:ℝ=>Complex.exp (-b*((a+t:ℝ):ℂ))
    e*(T0*M 0+T1*M 1)=(∫ t:ℝ in 0..(1/128:ℝ),(T0+t*T1)*osc t) ∧
    e*(T1*M 0)=(∫ t:ℝ in 0..(1/128:ℝ),T1*osc t) ∧
    e*(256*(T0*M 1)+128*(T1*M 2))=
      256*(∫ t:ℝ in 0..(1/128:ℝ),(t:ℂ)*T0*osc t)+128*(∫ t:ℝ in 0..(1/128:ℝ),(t:ℂ)^2*T1*osc t) ∧
    e*(w*Complex.exp (-b/256))=w*Complex.exp (-b*((a+1/256:ℝ):ℂ)):=by
  intro M e osc
  have shift (t:ℝ):osc t=e*Complex.exp (-b*t):=by dsimp only [osc,e];push_cast;rw [mul_add,Complex.exp_add]
  have moment (j:ℕ) (c:ℂ) : (∫ t:ℝ in 0..(1/128:ℝ),(t:ℂ)^j*c*osc t)=e*(c*M j):=by
    have eq (t:ℝ):(t:ℂ)^j*c*osc t=e*c*((t:ℂ)^j*Complex.exp (-b*t)):=by rw [shift];ring
    simp_rw [eq];rw [intervalIntegral.integral_const_mul];dsimp only [M];ring
  have m0 (c:ℂ): (∫ t:ℝ in 0..(1/128:ℝ),c*osc t)=e*(c*M 0):=by simpa only [pow_zero,one_mul] using moment 0 c
  have m1 (c:ℂ): (∫ t:ℝ in 0..(1/128:ℝ),(t:ℂ)*c*osc t)=e*(c*M 1):=by simpa only [pow_one] using moment 1 c
  have co:Continuous osc:=by dsimp only [osc];fun_prop
  refine ⟨?_,(m0 T1).symm,?_,?_⟩
  · simp_rw [add_mul];rw [intervalIntegral.integral_add (f:=fun t:ℝ=>T0*osc t) (g:=fun t:ℝ=>(t:ℂ)*T1*osc t) ((continuous_const.mul co).intervalIntegrable ..)
      ((show Continuous (fun t:ℝ=>(t:ℂ)*T1*osc t) by fun_prop).intervalIntegrable ..),m0,m1];ring
  · rw [m1,moment];ring
  · change _=w*osc (1/256);rw [shift];push_cast;ring_nf
end KS.Stability
