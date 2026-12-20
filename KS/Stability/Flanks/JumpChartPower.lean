import KS.Stability.Flanks.JumpChart
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
namespace MacroFlankGateChart
variable {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ} {j:PhysicalFiniteHeightLayer φ hφ}
theorem price_integral (w:MacroFlankGateChart j) (mL mR:ℝ→ℝ) {h f g B T:ℝ}
    (vp:0<w.V) (lu:w.l≤w.u) (len:w.stop-w.start≤T) (fp:0≤f) (gp:0≤g)
    (reg:∀ side:Bool,let m:=if side then mR else mL
      let sign:ℝ:=if side then 1 else -1
      MacroFlankPlatformRegular j w.Y m w.s w.l w.u w.V h w.rad sign ∧
      macroFlankVarianceIntegral j w.Y m w.s w.l w.u w.V h w.rad sign≤B*T*w.rad*w.V^(2-2/24000:ℝ)) :
    (∫ τ in w.start..w.stop,w.price h f g mL mR τ)≤(f+2*g*B)*T*w.V^(3-2/24000:ℝ) := by
  let L:=macroFlankGateWing j w.Y mL w.s w.V h w.rad (-1)
  let R:=macroFlankGateWing j w.Y mR w.s w.V h w.rad 1
  obtain ⟨iL,Lh⟩:=macro_flank_gate_wing_of_platform lu (reg false).1
  obtain ⟨iR,Rh⟩:=macro_flank_gate_wing_of_platform lu (reg true).1
  have LI:IntervalIntegrable L volume w.start w.stop:=iL
  have RI:IntervalIntegrable R volume w.start w.stop:=iR
  have sum:(∫ τ in w.start..w.stop,L τ)+(∫ τ in w.start..w.stop,R τ)≤
      2*(B*T*w.rad*w.V^(2-2/24000:ℝ)):=by
    have leL:(∫ τ in w.start..w.stop,L τ)≤_:=Lh.trans_le (reg false).2
    have leR:(∫ τ in w.start..w.stop,R τ)≤_:=Rh.trans_le (reg true).2
    linarith only [leL,leR]
  change (∫ τ in w.start..w.stop,f*w.V^(3-2/24000:ℝ)+g*(w.V/w.rad)*(L τ+R τ))≤_
  rw [intervalIntegral.integral_add intervalIntegrable_const ((LI.add RI).const_mul _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_add LI RI]
  apply (add_le_add (mul_le_mul_of_nonneg_right len (mul_nonneg fp (Real.rpow_nonneg vp.le _)))
    (mul_le_mul_of_nonneg_left sum (mul_nonneg gp (div_nonneg vp.le w.rp.le)))).trans_eq
  have pow:w.V*w.V^(2-2/24000:ℝ)=w.V^(3-2/24000:ℝ):=by
    conv_lhs=>lhs;rw [←Real.rpow_one w.V]
    rw [←Real.rpow_add vp];congr 1;norm_num
  have roll:g*(w.V/w.rad)*(2*(B*T*w.rad*w.V^(2-2/24000:ℝ)))=2*g*B*T*(w.V*w.V^(2-2/24000:ℝ)):=by
    field_simp [w.rp.ne']
  rw [roll,pow];ring
end MacroFlankGateChart

/-- All indices are the actual labelled windows. The paid wing binding is made
before the count is used. -/
theorem macro_flank_chart_sum {ι:Type*} [Fintype ι] (I:ι→Finset ℕ)
    {V h B H G f g Z ν:ℝ} (v1:1≤V) (hp:0<h) (bp:0≤B) (Hp:0≤H)
    (Gp:0≤G) (fp:0≤f) (gp:0≤g) (Zp:0≤Z) (np:0<ν)
    (energy price ref curvature:ι→ℕ→ℝ) :
    let T:=h*V^(1/6000:ℝ);let rad:=h*V*V^(1/12000:ℝ)
    let K:=macroFlankJumpConstant
    let C₀:=(Z*G+G*(f+2*g*B)+2*K*H/(1/16:ℝ))/ν
    ((∑ i,(I i).card):ℝ)*(V^2*rad)≤G*T*V^(3-1/24000:ℝ) →
    (∀ i,∀ n∈I i,energy i n≤Z*(V^2*rad)) →
    (∀ i,∀ n∈I i,price i n≤(f+2*g*B)*T*V^(3-2/24000:ℝ)) →
    (∑ i,∑ n∈I i,ref i n)≤H*T*rad*V^(2-1/24000:ℝ) →
    (∀ i,∀ n∈I i,ν*curvature i n≤energy i n+price i n+
      (2/(V^(1-1/1000000:ℝ)/16))*(K*V^2/rad)*ref i n) →
    (∑ i,∑ n∈I i,curvature i n)≤C₀*T*V^(3-1/28000:ℝ) := by
  classical
  intro T rad K C₀ count start each budget balance
  let S:=Finset.univ.sigma I
  have vp:=zero_lt_one.trans_le v1
  have tp:0<T:=by dsimp only [T];positivity
  have rp:0<rad:=by dsimp only [rad];positivity
  have ncap:(S.card:ℝ)*(V^2*rad)≤G*T*V^(3-1/24000:ℝ):=by simpa only [S,Finset.card_sigma,Nat.cast_sum] using count
  have nupper:=(macro_flank_variance_sum S vp hp (B:=0) (by norm_num) (fun _=>0) ncap (fun _ _=>by simp)).1
  have init:(∑ x∈S,energy x.1 x.2)≤(Z*G)*T*V^(3-1/24000:ℝ):=by
    calc _≤∑ _x∈S,Z*(V^2*rad):=Finset.sum_le_sum (fun x hx=>start _ _ (Finset.mem_sigma.mp hx).2)
         _ = Z*((S.card:ℝ)*(V^2*rad)):=by simp;ring
         _ ≤ _ := (mul_le_mul_of_nonneg_left ncap Zp).trans_eq (by ring)
  have ex:V^(1/24000:ℝ)*V^(3-2/24000:ℝ)=V^(3-1/24000:ℝ):=by rw [←Real.rpow_add vp];congr 1;norm_num
  have prices:(∑ x∈S,price x.1 x.2)≤(G*(f+2*g*B))*T*V^(3-1/24000:ℝ):=by
    calc _≤∑ _x∈S,(f+2*g*B)*T*V^(3-2/24000:ℝ):=Finset.sum_le_sum (fun x hx=>each _ _ (Finset.mem_sigma.mp hx).2)
         _ = (S.card:ℝ)*((f+2*g*B)*T*V^(3-2/24000:ℝ)):=by simp
         _ ≤ _ := (mul_le_mul_of_nonneg_right nupper (by positivity)).trans_eq (by linear_combination G*(f+2*g*B)*T*ex)
  have power:=macro_flank_gate_power S (β:=(1/28000:ℝ)) (θ:=(1/1000000:ℝ))
    (β₀:=(1/24000:ℝ)) (β₁:=(1/24000:ℝ)) (β₂:=(1/24000:ℝ)) (amp:=(1/16:ℝ))
    v1 rp tp.le (by norm_num) np macroFlankJumpConstant_nonneg (mul_nonneg Zp Gp) (by positivity) Hp
    (by norm_num) (by norm_num) (by norm_num) (fun x=>curvature x.1 x.2) (fun x=>energy x.1 x.2)
    (fun x=>price x.1 x.2) (fun x=>ref x.1 x.2)
    (by intro x hx;convert balance _ _ (Finset.mem_sigma.mp hx).2 using 1; ring)
    init prices (by simpa only [S,Finset.sum_sigma] using budget)
  simpa only [S,Finset.sum_sigma,C₀,K] using power

end KS.Stability
