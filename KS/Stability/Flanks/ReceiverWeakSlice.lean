import KS.Stability.Flanks.LocalizedAncestorReserve
import KS.Stability.Flanks.LocalizedWeakFlux
import KS.Stability.Flanks.LocalizedMaterial
import KS.Stability.Flanks.ReceiverPressureIntegral
import KS.Stability.SeparatedScales.ReceiverWeakPrice
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

local notation "κ₀" => (1/10000000000:ℝ)
local notation "α₀" => (3/10000000000:ℝ)
set_option maxHeartbeats 800000 in
theorem macro_flank_receiver_weak_slice (d : ℝ) (D1 : 1≤d)
    (budget : 4+(1/10000000000:ℝ)<d*((1/10000000000:ℝ)/2000)) :
    ∃ m : ℝ,1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V₀ : ℝ) (n : ℕ),let amps:=scaleAmplitude V₀ (κ₀/2000)
    let V:=amps n
    1≤V₀ → m≤V → ∀ (w : JointWallPhysicalReceiverWindow φ hφ amps n d α₀)
    (t : ℝ),t∈Ioo w.a w.b →
    let l:=w.L t
    let r:=l+w.D t
    let j:=fun i=>(w.history i).layer
    (∀ x∈Ioo l r,(j (Fin.last n)).age*V^(2-κ₀)/2≤(j (Fin.last n)).bareObservation 0 0 t x) →
    ∀ (c δ : ℝ) (rp : 0<V^(-1/3+δ)) (Y : ℝ→ℝ),(∀ x,x∉Ioo l r → Y x=0 ∧ deriv Y x=0) →
    ContDiff ℝ 1 Y → HasCompactSupport Y → (∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv Y) x) →
    (∀ u v,AbsolutelyContinuousOnInterval (deriv Y) u v) → MemLp (deriv (deriv Y)) 2 volume →
    (∀ᵐ x ∂volume,Y x≠0 → receiverWeakFlankPoint φ hφ c δ V t x) →
    let q:=physicalTwoFlankWeight φ hφ _ rp (V^(1-c)) (31/25) (5/4)
    let U:=physicalKSHeightSlope φ hφ t
    let S:=fun x=>deriv (fun y=>∑ i,(j i).observe 0 0 y t) x+deriv (fun y=> -(Real.log (q t y))/2) x
    let mat:=fun x=>(deriv (fun s=>q s x) t+U x*deriv (q t) x)/(2*q t x)
    let price:=fun x=>physicalFiniteSignedWeakPressure j 0 0 (t,x)+mat x
    (∫ x, -(deriv (deriv Y) x+(S x)^2*Y x)^2+(2*(S x*deriv Y x)+deriv S x*Y x)^2+
      (deriv Y x)^2-(S x*Y x)^2)+(∫ x,price x*(Y x)^2)+(∫ x,(deriv (deriv Y) x)^2)/4+
      (V^(4/3-α₀-2*κ₀)/512)*(∫ x,(Y x)^2)≤0 := by
  have hk : 0<κ₀:=by norm_num
  have hk₁ : κ₀≤1:=by norm_num
  have ha : 0<α₀:=by norm_num
  have gap : 2*κ₀<α₀:=by norm_num
  have power : 0<4/3-α₀-2*κ₀:=by norm_num
  obtain ⟨k,hm,anc⟩:=macro_flank_localized_ancestor_reserve hk hk₁ D1 budget ha gap power
    (by norm_num : (0:ℝ)≤4104) (by norm_num : (0:ℝ)≤68) 16 (le_refl _)
  obtain ⟨u,_,integr⟩:=macro_flank_receiver_pressure_integral hk hk₁ D1 budget ha
  obtain ⟨z,large⟩:=Filter.eventually_atTop.1 ((tendsto_rpow_atTop power).eventually (eventually_ge_atTop 65536))
  refine ⟨max k (max u z),hm.trans_le (le_max_left ..),?_⟩
  intro φ hφ V₀ n amps V h0 active w t ht l r j deep c δ rp Y off cy compact dz ac i₂ weak q U S mat price
  have kv : k≤V:=(le_max_left ..).trans active
  have uv : u≤V:=(le_max_left ..).trans ((le_max_right ..).trans active)
  have zv : z≤V:=(le_max_right ..).trans ((le_max_right ..).trans active)
  have vp:=zero_lt_one.trans (hm.trans_le kv)
  have kp:=Real.rpow_pos_of_pos vp (1-c)
  have amp (i : Fin (n+1)) : 1≤amps i.val:=Real.one_le_rpow h0 (pow_nonneg (by linarith only [hk₁]) _)
  have age (i : Fin (n+1)) : 1≤(j i).age:=by rw [(w.history i).age];exact Real.one_le_rpow (amp i) (zero_le_one.trans D1)
  have hc:=mem_Icc_of_Ioo ht
  have tp:=w.start.trans_le hc.1
  have hw:=w.wide t hc
  have lr : l<r:=lt_add_of_pos_right _ hw
  have point (i : Fin (n+1)) (x : ℝ) (hx : x∈Icc l r):=finite_HL_receiver_point_data (w.history i) (amp i) (w.time i hc) (w.space i t hc x hx)
  have tl (i : Fin (n+1)) : t∈Icc (j i).a (j i).b:=(point i l ⟨le_rfl,lr.le⟩).1
  have buf (i : Fin (n+1)) (x : ℝ) (hx : x∈Icc l r) :
      x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)):=by
    obtain ⟨lo,hi⟩:=(point i x hx).2.1
    have pos:=mul_nonneg (zero_le_one.trans (age i)) (j i).L.coe_nonneg
    simp only [zero_mul,add_zero]
    constructor <;> linarith only [lo,hi,pos]
  let P:=V^(4/3-α₀-2*κ₀)
  let A:=deriv (fun y=>∑ i,(j i).observe 0 0 y t)
  let a:=deriv (fun y=> -(Real.log (q t y))/2)
  let M:=∫ x,(Y x)^2
  let D:=∫ x,(deriv (deriv Y) x)^2
  let F:=fun x=>physicalFiniteSignedWeakPressure j 0 0 (t,x)
  let sp:=∫ x, -(deriv (deriv Y) x+(S x)^2*Y x)^2+(2*(S x*deriv Y x)+deriv S x*Y x)^2+(deriv Y x)^2-(S x*Y x)^2
  have NY : MemLp Y 2 volume:=cy.continuous.memLp_of_hasCompactSupport compact
  have N₁ : MemLp (deriv Y) 2 volume:=(cy.continuous_deriv (by decide)).memLp_of_hasCompactSupport compact.deriv
  have ancestor:=anc V₀ n h0 kv w t ht deep Y off (cy.differentiable (by decide)) dz
    (fun _ _=>cy.contDiffOn.absolutelyContinuousOnInterval) ac NY N₁ i₂
  have ip:=integr V₀ n h0 uv w.history t l (w.D t) tp (fun i=>w.time i hc) tl
    (fun i x hx=>w.space i t hc x (mem_Icc_of_Ioo hx)) _ rp _ kp Y NY (fun x hx=>(off x hx).1)
  obtain ⟨b,_,_,eb,bk,bl⟩:=actual_finite_ancestor_common_extension j 0 0 t l r tp lr tl buf
  obtain ⟨fb,_,_,sf,kf,lf⟩:=reverse_joint_flank_wall_gauge j _ rp kp (by norm_num : (0:ℝ)≤31/25)
    (by norm_num : (31/25:ℝ)<5/4) (by norm_num) t l (w.D t) tp hw tl buf
  have pe : 4/3-(3/10000000000+2/10000000000:ℝ)=4/3-α₀-2*κ₀:=by norm_num
  have coeff : ∀ᵐ x ∂volume,Y x≠0 → 146*(a x)^4+36*(deriv a x)^2≤P/65536 ∧ |deriv U x/2+mat x|≤P/65536:=by
    filter_upwards [weak] with x hx
    intro nz
    obtain ⟨h,_,p⟩:=hx nz rp
    exact ⟨by simpa only [pe] using h,by simpa only [pe] using p⟩
  have bend:=macro_flank_localized_weak_flux (A:=A) (a:=a) lf bl (fun x hx=>sf (mem_Icc_of_Ioo hx))
    (fun x hx=>eb (mem_Icc_of_Ioo hx)) off cy compact dz ac i₂ (coeff.mono (fun _ h n=>(h n).1))
  have flow:=macro_flank_localized_material _ rp kp tp F Y cy.continuous compact (P/65536) ip
    (coeff.mono (fun _ h n=>(h n).2))
  change 4104*(∫ x,(A x^2*Y x)^2)+68*(∫ x,(deriv A x*Y x)^2)+(∫ x,F x*(Y x)^2)-
    (∫ x,deriv U x*(Y x)^2)/2≤D/(16*16)-3*P/1024*M at ancestor
  change sp≤ -(5/16:ℝ)*D+4104*(∫ x,(A x^2*Y x)^2)+68*(∫ x,(deriv A x*Y x)^2)+(30*(P/65536)+4)*M at bend
  change (∫ x,price x*(Y x)^2)≤(∫ x,F x*(Y x)^2)-(∫ x,deriv U x*(Y x)^2)/2+P/65536*M at flow
  change sp+(∫ x,price x*(Y x)^2)+D/4+P/512*M≤0
  have Mp : 0≤M:=integral_nonneg (fun _=>sq_nonneg _)
  have Dp : 0≤D:=integral_nonneg (fun _=>sq_nonneg _)
  have paid : 65536*M≤P*M:=mul_le_mul_of_nonneg_right (large V zv) Mp
  linarith only [ancestor,bend,flow,paid,Mp,Dp]

end KS.Stability
