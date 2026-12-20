import KS.Stability.Reverse.JointLocalGridPowers
open Set Filter
namespace KS.Stability

/-- All short-tail capture conditions follow from a single terminal depth
h V^(2−θ), with the original macro grid h V^(κ/3000) and no restarting. -/
theorem reverse_joint_local_capture_powers {κ θ C B N : ℝ} (hk : 0<κ)
    (θp : 0≤θ) (ht : θ<κ/12000) (C1 : 1≤C) (_Bp : 0<B) (Np : 0<N) :
    ∀ᶠ V : ℝ in atTop,∀ h : ℝ,0<h →
      let T := h*V^(κ/3000)
      let τ := h*V^(-θ)/(16*C)
      let t := T-τ
      let D := h*V^(2-θ)
      let A := D/(8*V)/h
      let k := Real.sqrt (N*V^(2-κ/500)/h)
      let ρ := k*Real.sqrt t
      let δ := h*ρ
      let travel := (h+8*t)*ρ
      let step := T*V^(1-κ/6000)
      0<t ∧ t≤T ∧ T-t≤D/(8*C*V^2) ∧ B*V^(2-κ/500)/A≤A/4 ∧
        6*ρ≤A ∧ δ+travel<h*A/4 ∧ δ+travel≤(A/2)*(T-t) ∧ step<t*A := by
  let b := κ/3000
  let u := κ/6000
  let a := 1-κ/1000+b/2
  have Cp := zero_lt_one.trans_le C1
  have absorb (x y K : ℝ) (xy : x<y) : ∀ᶠ V : ℝ in atTop,K*V^x≤V^y := by
    filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_rpow_atTop (sub_pos.mpr xy)).eventually (eventually_ge_atTop K)] with V vp big
    have H := mul_le_mul_of_nonneg_right big (Real.rpow_nonneg vp.le x)
    rwa [←Real.rpow_add vp,sub_add_cancel] at H
  have expo : a+b<1-2*θ := by dsimp only [a,b]; linarith only [hk,ht]
  have ecap : 2-κ/500<2*(1-θ) := by linarith only [hk,ht]
  have esp : 1-u<1-θ := by dsimp only [u]; linarith only [hk,ht]
  filter_upwards [eventually_ge_atTop (1:ℝ),absorb _ _ (2560*C*Real.sqrt N) expo,
    absorb _ _ (256*B) ecap,absorb _ _ 32 esp] with V V1 tube ee ss
  intro h hp T τ t D A k ρ δ travel step
  have vp := zero_lt_one.trans_le V1
  have b1 : 1≤V^b := Real.one_le_rpow V1 (by dsimp only [b]; positivity)
  have vn : 0<V^(-θ) := Real.rpow_pos_of_pos vp _
  have vn1 := Real.rpow_le_one_of_one_le_of_nonpos V1 (neg_nonpos.mpr θp)
  have vA := Real.rpow_pos_of_pos vp (1-θ)
  have Tp : 0<T := mul_pos hp (Real.rpow_pos_of_pos vp _)
  have tp : 0<τ := div_pos (mul_pos hp vn) (by positivity)
  have old : h≤T := by dsimp only [T]; nlinarith only [mul_le_mul_of_nonneg_left b1 hp.le]
  have small : 2*τ≤h := by
    dsimp only [τ]; rw [mul_div_assoc']; apply (div_le_iff₀ (show 0<16*C by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left vn1 hp.le,mul_le_mul_of_nonneg_left C1 hp.le,hp]
  have tpos : 0<t := by dsimp only [t]; linarith only [small,old,Tp]
  have tT : t≤T := by dsimp only [t]; linarith only [tp]
  have two : T≤2*t := by dsimp only [t]; linarith only [small,old]
  have span : T-t=τ := by dsimp only [t]; ring
  have Aeq : A=V^(1-θ)/8 := by
    have vpow : V^(2-θ)=V^(1-θ)*V := by rw [show (2-θ)=(1-θ)+1 by ring,Real.rpow_add vp,Real.rpow_one]
    dsimp only [A,D]; rw [vpow]; field_simp
  have a2 : (V^(1-θ))^2=V^(2*(1-θ)) := by rw [←Real.rpow_natCast _ 2,←Real.rpow_mul vp.le]; congr 1; norm_num; ring
  have nn : V^(1-2*θ)=V^(1-θ)*V^(-θ) := by rw [←Real.rpow_add vp]; congr 1; ring
  have rd : D=h*(V^2*V^(-θ)) := by
    dsimp only [D]; rw [←Real.rpow_natCast V 2,←Real.rpow_add vp]; congr 2
  have maxr : k*Real.sqrt T=Real.sqrt N*V^a := by
    dsimp only [k,T]; rw [←Real.sqrt_mul (div_pos (mul_pos Np (Real.rpow_pos_of_pos vp _)) hp).le]
    have eq : N*V^(2-κ/500)/h*(h*V^b)=N*V^((2-κ/500)+b) := by rw [Real.rpow_add vp]; field_simp
    rw [eq,Real.sqrt_mul Np.le,Real.sqrt_eq_rpow (V^((2-κ/500)+b)),←Real.rpow_mul vp.le]
    congr 2; dsimp only [a]; ring
  have kp : 0≤k := Real.sqrt_nonneg _
  have rpos : 0≤ρ := mul_nonneg kp (Real.sqrt_nonneg _)
  have rmax : ρ≤Real.sqrt N*V^a := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt tT) kp).trans_eq maxr
  have uprod : ρ*V^b≤Real.sqrt N*V^(a+b) := by
    rw [Real.rpow_add vp a b]; exact (mul_le_mul_of_nonneg_right rmax (Real.rpow_nonneg vp.le _)).trans_eq (by ring)
  have rB := mul_le_mul_of_nonneg_left b1 rpos
  have htB : δ+travel≤10*h*(Real.sqrt N*V^(a+b)) := by
    dsimp only [δ,travel]
    have tr := mul_le_mul_of_nonneg_right tT rpos
    change t*ρ≤(h*V^b)*ρ at tr
    nlinarith only [tr,mul_le_mul_of_nonneg_left uprod hp.le,mul_le_mul_of_nonneg_left rB hp.le]
  have captime : δ+travel≤(A/2)*τ := by
    dsimp only [τ]; rw [Aeq,←mul_div_assoc]
    apply (le_div_iff₀ (show 0<16*C by positivity)).mpr
    have u1 := mul_le_mul_of_nonneg_right htB (show 0≤16*C by positivity)
    rw [nn] at tube
    nlinarith only [u1,mul_le_mul_of_nonneg_left tube hp.le]
  have wh : δ+travel<h*A/4 := by
    have boundτ : τ<h/2 := by
      dsimp only [τ]; apply (div_lt_iff₀ (show 0<16*C by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left vn1 hp.le,mul_le_mul_of_nonneg_left C1 hp.le,hp]
    exact captime.trans_lt (by nlinarith only [mul_lt_mul_of_pos_left boundτ (show 0<A by rw [Aeq]; positivity)])
  have tiny : 6*ρ≤A := by
    rw [nn] at tube
    have nbound := mul_le_mul_of_nonneg_left vn1 vA.le
    have u1 := mul_le_mul_of_nonneg_left C1 (mul_nonneg (Real.sqrt_nonneg N) (Real.rpow_nonneg vp.le (a+b)))
    rw [Aeq]; nlinarith only [tube,nbound,uprod,rB,u1,Real.sqrt_nonneg N,Real.rpow_nonneg vp.le (a+b)]
  refine ⟨tpos,tT,?_,?_,tiny,wh,span ▸ captime,?_⟩
  · rw [span,rd]; dsimp only [τ]; field_simp; nlinarith only [mul_nonneg hp.le (mul_nonneg (sq_nonneg V) vn.le)]
  · rw [Aeq]; apply (div_le_iff₀ (show 0<V^(1-θ)/8 by positivity)).mpr
    nlinarith only [ee,a2]
  · dsimp only [step]; rw [Aeq]
    nlinarith only [mul_le_mul_of_nonneg_left ss Tp.le,mul_le_mul_of_nonneg_right two vA.le,mul_pos Tp vA]

end KS.Stability

