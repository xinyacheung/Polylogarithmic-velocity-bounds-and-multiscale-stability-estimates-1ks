import KS.Stability.Flanks.ReceiverJointPrice
import KS.Stability.Flanks.SignedPriceIntegral
import KS.Stability.Flanks.ReceiverPressureIntegral
import KS.Stability.Flanks.PhysicalBending
import KS.Stability.Reverse.PhysicalWeightedPair
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem macro_flank_receiver_bad_slice {κ d α δ : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) (ha : 0<α) (hd : 0<δ) (hs : δ≤1/3) :
    ∃ B m : ℝ,0≤B ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V₀ : ℝ) (n : ℕ),let A:=scaleAmplitude V₀ (κ/2000)
    let V:=A n
    1≤V₀ → m≤V → ∀ (p : (i : Fin (n+1))→HLProtectedReceiver φ hφ (A i.val) d α)
    (t l w c : ℝ),0<t → 0<w → 0≤c → (∀ i,t∈Icc (p i).start (p i).finish) →
    (∀ i x,x∈Icc l (l+w) → |x-(p i).center t|≤3*(p i).width) →
    ∀ (rp : 0<V^(-1/3+δ)) {u du z : CellL2},CellZeroTraceJet u du z →
    let j:=fun i=>(p i).layer
    let q:=physicalTwoFlankWeight φ hφ _ rp (V^(1-c)) (31/25) (5/4)
    let a:=fun x=> -(Real.log (q t x))/2
    let U:=physicalKSHeightSlope φ hφ t
    let β:=fun x=>(∑ i,(j i).observe 0 0 x t)+a x
    let Y:=fun x=>Real.exp (β x)*((Real.sqrt w)⁻¹*jetRep z ((x-l)/w))
    let S:=fun x=>deriv (fun y=>∑ i,(j i).observe 0 0 y t) x+deriv a x
    let price:=fun x=>physicalFiniteSignedWeakPressure j 0 0 (t,x)+(deriv (fun s=>q s x) t+U x*deriv (q t) x)/(2*q t x)
    let E:=roughCellPair (fun y=>Real.exp (2*∑ i,(j i).observe 0 0 (l+w*y) t)/q t (l+w*y)) u u
    (∫ x, -(deriv (deriv Y) x+(S x)^2*Y x)^2+(2*(S x*deriv Y x)+deriv S x*Y x)^2+
      (deriv Y x)^2-(S x*Y x)^2)+(∫ x,price x*(Y x)^2)≤B*V^(4/3+4*c)*E-(5/16:ℝ)*(∫ x,(deriv (deriv Y) x)^2) := by
  obtain ⟨B,m,bp,hm,joint⟩:=macro_flank_receiver_joint_price hk hk₁ D1 budget ha hd hs
  obtain ⟨k,_,integr⟩:=macro_flank_receiver_pressure_integral hk hk₁ D1 budget ha
  refine ⟨B,max m k,bp,hm.trans_le (le_max_left ..),?_⟩
  intro φ hφ V₀ n A V h0 active p t l w c ht hw hc times near rp u du z jet j q a U β Y S price E
  have mv : m≤V:=(le_max_left ..).trans active
  have kv : k≤V:=(le_max_right ..).trans active
  have vp:=zero_lt_one.trans (hm.trans_le mv)
  have kp:=Real.rpow_pos_of_pos vp (1-c)
  have h₀ : (0:ℝ)≤31/25:=by norm_num
  have h₁ : (31/25:ℝ)<5/4:=by norm_num
  have hp : (0:ℝ)<1-3*(5/4:ℝ)^4/20:=by norm_num
  have amp (i : Fin (n+1)) : 1≤A i.val:=Real.one_le_rpow h0 (pow_nonneg (by linarith only [hk₁]) _)
  have age (i : Fin (n+1)) : 1≤(j i).age:=by rw [(p i).age];exact Real.one_le_rpow (amp i) (zero_le_one.trans D1)
  have point (i : Fin (n+1)) (x : ℝ) (hx : x∈Icc l (l+w)):=finite_HL_receiver_point_data (p i) (amp i) (times i) (near i x hx)
  have tl (i : Fin (n+1)) : t∈Icc (j i).a (j i).b:=(point i l ⟨le_rfl,by linarith only [hw]⟩).1
  have buf (i : Fin (n+1)) (x : ℝ) (hx : x∈Icc l (l+w)) :
      x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)):=by
    obtain ⟨lo,hi⟩:=(point i x hx).2.1
    have pos:=mul_nonneg (zero_le_one.trans (age i)) (j i).L.coe_nonneg
    simp only [zero_mul,add_zero]
    constructor <;> linarith only [lo,hi,pos]
  obtain ⟨fb,eb,db,sb,k',lk⟩:=reverse_joint_flank_wall_gauge j _ rp kp h₀ h₁ hp t l w ht hw tl buf
  obtain ⟨_,_,_,NY,_,_,off⟩:=reverse_joint_flank_canonical_regularity j _ rp kp h₀ h₁ hp jet t l w ht hw tl buf
  have out (x : ℝ) (hx : x∉Ioo l (l+w)) : Y x=0:=(off x (by simpa only [mem_Ioo,not_and_or,not_lt] using hx)).1
  have ip:=integr V₀ n h0 kv p t l w ht times tl (fun i x hx=>near i x (mem_Icc_of_Ioo hx)) _ rp _ kp Y NY out
  have raw:=joint V₀ n h0 mv p t l w c ht hw hc times near rp
  have inte:=macro_flank_signed_price_integral (S:=S) NY out lk (fun x hx=>sb (mem_Icc_of_Ioo hx)) ip
    (K:=B*V^(4/3+4*c)) (by filter_upwards [raw] with x hx;intro h;have H:=hx h;simpa only [add_assoc] using H)
  have bend:=macro_flank_physical_bending j _ rp kp h₀ h₁ hp jet t l w ht hw tl buf
  obtain ⟨b₀,a₀,bv,hB,⟨k₀,hA⟩,_⟩:=reverse_joint_reference_gauge β S l w hw fb eb db sb lk
  obtain ⟨D,Z,H⟩ : ∃ D Z,C1ZeroExtension (ancestorExp b₀ u) D Z :=
    ⟨_,_,zero_trace_jet_C1 (ancestor_exp_rough_jet jet b₀ a₀ hB hA)⟩
  let Y' := fun x : ℝ => (Real.sqrt w)⁻¹*jetRep Z ((x-l)/w)
  have YY : Y'=Y := reverse_joint_canonical_gauge β (zero_trace_jet_C1 jet) b₀ H l w hw bv
  have mass:=reverse_physical_weighted_pair b₀ u D Z H l w hw (fun _=>1)
  simp only [one_mul] at mass
  change (∫ x,(Y' x)^2)=_ at mass
  rw [YY] at mass
  have massE : (∫ x,(Y x)^2)=E:=by
    apply mass.trans
    apply integral_congr_ae (μ:=cellMeasure)
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with y hy
    rw [bv y (mem_Icc_of_Ioc hy)]
    have pos:=(physicalTwoFlankWeight_bounds φ hφ _ rp (V^(1-c)) h₀ h₁ hp t (l+w*y))
    have pp : 0<q t (l+w*y):=pos.1.trans_le pos.2.1
    dsimp only [β,a]
    rw [show 2*((∑ i,(j i).observe 0 0 (l+w*y) t)+ -(Real.log (q t (l+w*y)))/2)=
      2*(∑ i,(j i).observe 0 0 (l+w*y) t)-Real.log (q t (l+w*y)) by ring,Real.exp_sub,Real.exp_log pp]
  change 513*(∫ x,((S x)^2*Y x)^2)+34*(∫ x,(deriv S x*Y x)^2)+4*(∫ x,(Y x)^2)+(∫ x,price x*(Y x)^2)≤B*V^(4/3+4*c)*(∫ x,(Y x)^2) at inte
  change (∫ x, -(deriv (deriv Y) x+(S x)^2*Y x)^2+(2*(S x*deriv Y x)+deriv S x*Y x)^2+(deriv Y x)^2-(S x*Y x)^2)≤ -(5/16:ℝ)*(∫ x,(deriv (deriv Y) x)^2)+513*(∫ x,((S x)^2*Y x)^2)+34*(∫ x,(deriv S x*Y x)^2)+4*(∫ x,(Y x)^2) at bend
  rw [←massE]
  linarith only [bend,inte]

end KS.Stability
