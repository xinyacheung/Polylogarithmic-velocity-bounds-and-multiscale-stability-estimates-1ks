import KS.Stability.Flanks.ReceiverAncestorPrice
import KS.Stability.Flanks.ReceiverBadPrices
import KS.Stability.Reverse.JointProtectedMixedCoefficients
import KS.Stability.Reverse.JointFlankWallGauge
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem macro_flank_receiver_joint_price {κ d α δ : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) (ha : 0<α) (hd : 0<δ) (hs : δ≤1/3) :
    ∃ B m : ℝ,0≤B ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V₀ : ℝ) (n : ℕ),let A:=scaleAmplitude V₀ (κ/2000)
    let V:=A n
    1≤V₀ → m≤V → ∀ (p : (i : Fin (n+1))→HLProtectedReceiver φ hφ (A i.val) d α)
    (t l w c : ℝ),0<t → 0<w → 0≤c → (∀ i,t∈Icc (p i).start (p i).finish) →
    (∀ i x,x∈Icc l (l+w) → |x-(p i).center t|≤3*(p i).width) →
    ∀ rp : 0<V^(-1/3+δ),
    let j:=fun i=>(p i).layer
    let q:=physicalTwoFlankWeight φ hφ _ rp (V^(1-c)) (31/25) (5/4)
    let a:=deriv (fun y=> -(Real.log (q t y))/2)
    let U:=physicalKSHeightSlope φ hφ t
    let S:=fun x=>deriv (fun y=>∑ i,(j i).observe 0 0 y t) x+a x
    ∀ᵐ x ∂volume,x∈Ioo l (l+w) →
      513*(S x)^4+34*(deriv S x)^2+4+physicalFiniteSignedWeakPressure j 0 0 (t,x)+
      (deriv (fun s=>q s x) t+U x*deriv (q t) x)/(2*q t x)≤B*V^(4/3+4*c) := by
  have hg : 0<κ/2000 ∧ κ/2000<1:=⟨by positivity,by linarith only [hk₁]⟩
  obtain ⟨C,c1,jets⟩:=physicalKS_four_local_jets_of_amplitude_protected_past
  obtain ⟨m,hm,mix⟩:=reverse_joint_protected_mixed_coefficients ha hg (by norm_num : (0:ℝ)≤4104) (by norm_num : (0:ℝ)≤68) (zero_le_one.trans c1)
  obtain ⟨F,k,fp,kp,anc⟩:=macro_flank_receiver_ancestor_price hk hk₁ D1 budget ha
  obtain ⟨P,u,pp,up,price⟩:=macro_flank_receiver_bad_prices hd hs
  refine ⟨68*(C+1)^2+F+30*P+4,max m (max k u),by positivity,hm.trans_le (le_max_left ..),?_⟩
  intro φ hφ V₀ n A V h0 active p t l w c ht hw hc times near rp j q a U S
  have mv : m≤V:=(le_max_left ..).trans active
  have kv : k≤V:=(le_max_left ..).trans ((le_max_right ..).trans active)
  have uv : u≤V:=(le_max_right ..).trans ((le_max_right ..).trans active)
  have V1:=hm.le.trans mv
  have vp:=zero_lt_one.trans_le V1
  have amp (i : Fin (n+1)) : 1≤A i.val:=Real.one_le_rpow h0 (pow_nonneg (by linarith only [hg.2]) _)
  let A₀:=deriv (fun y=>∑ i,(j i).observe 0 0 y t)
  let Δ:=fun x=>∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
  have wt (i : Fin (n+1)) : (j i).θ=(A i.val)^(-(2/3+α)):=by rw [(p i).weight];congr 1;ring
  have θ (i : Fin (n+1)) : 0≤(j i).θ:=by rw [wt];exact Real.rpow_nonneg (zero_le_one.trans (amp i)) _
  have Δp (x : ℝ) : 0≤Δ x:=Finset.sum_nonneg (fun i _=>mul_nonneg (θ i) (sq_nonneg _))
  have age (i : Fin (n+1)) : 1≤(j i).age:=by rw [(p i).age];exact Real.one_le_rpow (amp i) (zero_le_one.trans D1)
  have point (i : Fin (n+1)) (x : ℝ) (hx : x∈Icc l (l+w)):=finite_HL_receiver_point_data (p i) (amp i) (times i) (near i x hx)
  have tl (i : Fin (n+1)) : t∈Icc (j i).a (j i).b:=(point i l ⟨le_rfl,by linarith only [hw]⟩).1
  have buf (i : Fin (n+1)) (x : ℝ) (hx : x∈Icc l (l+w)) :
      x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)):=by
    obtain ⟨lo,hi⟩:=(point i x hx).2.1
    have pos:=mul_nonneg (zero_le_one.trans (age i)) (j i).L.coe_nonneg
    simp only [zero_mul,add_zero]
    constructor <;> linarith only [lo,hi,pos]
  have raw (x : ℝ) (hx : x∈Ioo l (l+w)) : |deriv U (x+0*(t-0))|≤C*V^(4/3:ℝ):=by
    have past:=(point (Fin.last n) x (mem_Icc_of_Ioo hx)).2.2.1
    have H:=jets φ hφ (j (Fin.last n)).speed t x V V1 past.2.1 past.2.2 1 (by decide)
    simpa only [zero_mul,add_zero,iteratedDeriv_one,Nat.cast_one,show (1+1/3:ℝ)=4/3 by norm_num] using H
  have mx:=mix V₀ n φ hφ j h0 mv wt (fun i=>(p i).amplitude.le) ht (le_add_of_nonneg_right hw.le) tl buf age raw
  obtain ⟨b,_,_,sb,kb,lb⟩:=actual_finite_ancestor_common_extension j 0 0 t l (l+w) ht (lt_add_of_pos_right _ hw) tl buf
  obtain ⟨b',_,_,ss,kb',ls⟩:=reverse_joint_flank_wall_gauge j _ rp (Real.rpow_pos_of_pos vp (1-c)) (by norm_num : (0:ℝ)≤31/25) (by norm_num : (31/25:ℝ)<5/4) (by norm_num) t l w ht hw tl buf
  filter_upwards [mx,lb.ae_differentiableAt_real,ls.ae_differentiableAt_real] with x mx db ds
  intro hx
  have eqA : deriv (b:ℝ→ℝ) =ᶠ[𝓝 x] A₀:=Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) (fun y hy=>sb (mem_Icc_of_Ioo hy))
  have eqS : deriv (b':ℝ→ℝ) =ᶠ[𝓝 x] S:=Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) (fun y hy=>ss (mem_Icc_of_Ioo hy))
  have da:=db.congr_of_eventuallyEq eqA.symm
  have dS:=ds.congr_of_eventuallyEq eqS.symm
  have ae : a=fun y=>S y-A₀ y:=by funext y;dsimp only [S,A₀];ring
  have dif : deriv S x=deriv A₀ x+deriv a x:=by rw [ae,deriv_fun_sub dS da];ring
  have sum4 : (S x)^4≤8*((A₀ x)^4+(a x)^4):=by
    change (A₀ x+a x)^4≤_
    linarith only [mul_nonneg (sq_nonneg (A₀ x-a x)) (show 0≤5*(A₀ x+a x)^2+2*((A₀ x)^2+(a x)^2) by positivity)]
  have sum2 : (deriv S x)^2≤2*((deriv A₀ x)^2+(deriv a x)^2):=by rw [dif];nlinarith only [sq_nonneg (deriv A₀ x-deriv a x)]
  have old:=anc V₀ n h0 kv p t x times (fun i=>near i x (mem_Icc_of_Ioo hx))
  have prices:=price (p (Fin.last n)) V1 uv (zero_le_one.trans D1) (times _) (near _ x (mem_Icc_of_Ioo hx)) c hc
  change _≤F*V^(4/3:ℝ) at old
  change 146*(a x)^4+36*(deriv a x)^2≤P*V^(4/3+4*c) ∧ |deriv U x/2+(deriv (fun s=>q s x) t+U x*deriv (q t) x)/(2*q t x)|≤P*V^(4/3+4*c) at prices
  have mat:=(le_abs_self _).trans prices.2
  have core:=mx hx
  change 4104*(A₀ x)^4+68*(deriv A₀ x)^2≤Δ x/16+68*(C+1)^2*V^(4/3-2*α) at core
  change physicalFiniteSignedWeakPressure j 0 0 (t,x)-deriv U x/2+Δ x/4≤_ at old
  have e₁:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le V1 (by linarith only [ha,hc] : 4/3-2*α≤4/3+4*c)) (show 0≤68*(C+1)^2 by positivity)
  have e₂:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le V1 (by linarith only [hc] : (4/3:ℝ)≤4/3+4*c)) fp
  have one:=Real.one_le_rpow V1 (by linarith only [hc] : 0≤4/3+4*c)
  linarith only [core,sum4,sum2,prices.1,mat,old,e₁,e₂,one,Δp x,sq_nonneg (deriv a x),sq_nonneg ((a x)^2)]

end KS.Stability
