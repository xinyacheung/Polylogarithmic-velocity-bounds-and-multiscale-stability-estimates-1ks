import KS.Stability.Flanks.ReceiverWeakSlice
import KS.Stability.Flanks.PhysicalPartition
import KS.Stability.Flanks.PhysicalMass
import KS.Stability.Flanks.LatticePayment
import KS.Stability.JointWalls.TrueFootCharge
import KS.Stability.FiniteIntervals.HLUniformAncestorFootSource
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
theorem macro_flank_strong_cells_suffice {δ ε : ℝ} (ep : 0<ε) (small : 4*ε≤1/4) (scale : α₀+2*κ₀<4*δ) (d : ℝ) (D1 : 1≤d)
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
    ∀ (c : ℝ) (rp : 0<V^(-1/3+δ)) {u du z : CellL2},CellZeroTraceJet u du z →
    let R:=V^(-1/3+δ)
    let I:=Finset.Icc (⌊l/R⌋-1) (⌊r/R⌋+1)
    let χ:=macroFlankLatticeHat R
    let q:=physicalTwoFlankWeight φ hφ R rp (V^(1-c)) (31/25) (5/4)
    let b:=fun x=> -(Real.log (q t x))/2
    let U:=physicalKSHeightSlope φ hφ t
    let S:=fun x=>deriv (fun y=>∑ i,(j i).observe 0 0 y t) x+deriv b x
    let mat:=fun x=>(deriv (fun s=>q s x) t+U x*deriv (q t) x)/(2*q t x)
    let Q:=fun x=>physicalFiniteSignedWeakPressure j 0 0 (t,x)+mat x
    let Y:=fun x=>Real.exp ((∑ i,(j i).observe 0 0 x t)+b x)*((Real.sqrt (w.D t))⁻¹*jetRep z ((x-l)/(w.D t)))
    let η:=V^(4/3-α₀-2*κ₀)/512
    (∀ i∈I,(∃ x∈Icc l r,χ i x≠0 ∧ ¬receiverWeakFlankPoint φ hφ c δ V t x) →
      let X:=fun x=>χ i x*Y x
      macroFlankForm S Q X+4*ε*(∫ x,(deriv (deriv X) x)^2)≤ -η*(∫ x,(X x)^2)) →
    macroFlankForm S Q Y+ε*(∫ x,(deriv (deriv Y) x)^2)+η/2*
      roughCellPair (fun y=>Real.exp (2*∑ i,(j i).observe 0 0 (l+w.D t*y) t)/q t (l+w.D t*y)) u u≤0 := by
  have hk : 0<κ₀:=by norm_num
  have hk₁ : κ₀≤1:=by norm_num
  have ha : 0<α₀:=by norm_num
  have hg : 0<κ₀/2000 ∧ κ₀/2000<1:=by constructor <;> norm_num
  obtain ⟨k,hm,weak⟩:=macro_flank_receiver_weak_slice d D1 budget
  obtain ⟨u,_,pay⟩:=macro_flank_lattice_payment ep scale
  obtain ⟨s,_,foot⟩:=joint_wall_true_foot_charge ha hg
  obtain ⟨E,E0,fees⟩:=finite_HL_uniform_ancestor_foot_source hk hk₁ D1 budget
  refine ⟨max k (max u s),hm.trans_le (le_max_left ..),?_⟩
  intro φ hφ V₀ n amps V h0 active w t ht l r j deep c rp u₀ du z jet R I χ q b U S mat Q Y η strong
  have kv : k≤V:=(le_max_left ..).trans active
  have uv : u≤V:=(le_max_left ..).trans ((le_max_right ..).trans active)
  have sv : s≤V:=(le_max_right ..).trans ((le_max_right ..).trans active)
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
  have wt (i : Fin (n+1)) : (j i).θ=(amps i.val)^(-(2/3+α₀)):=by rw [(w.history i).weight];congr 1;ring
  have θ (i : Fin (n+1)) : 0≤(j i).θ:=by rw [wt];exact Real.rpow_nonneg (zero_le_one.trans (amp i)) _
  have h₀ : (0:ℝ)≤31/25:=by norm_num
  have h₁ : (31/25:ℝ)<5/4:=by norm_num
  have hP : (0:ℝ)<1-3*(5/4:ℝ)^4/20:=by norm_num
  obtain ⟨cuts,s₂,s₄,sp,paid,part⟩:=pay V uv l r
  have feesAll (X : ℝ→ℝ) (N : MemLp X 2 volume) (off : ∀ x,x∉Ioo l r → X x=0) :=
    (foot V₀ n φ hφ j t l (w.D t) E X N off h0 sv E0 wt (fun i=>(w.history i).amplitude.le) (by
      intro x hx i
      have H:=fees (w.history i) (amp i) t (w.time i hc) x (w.space i t hc x (mem_Icc_of_Ioo hx))
      exact ⟨H _ (by simp [j]),H _ (by simp [j])⟩)).1
  obtain ⟨cy,dz,ac,i₀,i₁,i₂,wall⟩:=reverse_joint_flank_canonical_regularity j R rp kp h₀ h₁ hP jet t l (w.D t) tp hw tl buf
  have mass:=macro_flank_physical_mass j R rp kp h₀ h₁ hP t l (w.D t) tp hw tl buf jet
  rw [←mass]
  apply macro_flank_physical_partition j tp hw tl θ buf R rp kp h₀ h₁ hP jet I χ
    (fun i hi=>(cuts i hi).1) (fun i hi=>(cuts i hi).2.1) s₂ s₄ ε η sp ep
    (fun x hx=>(part x (mem_Icc_of_Ioo hx)).1) (fun x hx=>(part x (mem_Icc_of_Ioo hx)).2) paid feesAll
  intro i hi
  by_cases exc : ∃ x∈Icc l r,χ i x≠0 ∧ ¬receiverWeakFlankPoint φ hφ c δ V t x
  · exact strong i hi exc
  let X:=fun x=>χ i x*Y x
  have cut (a b : ℝ):=reverse_joint_localized_pure_test Y (χ i) a b cy (ac a b) dz i₀ i₁ i₂ (cuts i hi).1 (cuts i hi).2.1
  have data:=cut l r
  have out (x : ℝ) (hx : x∉Ioo l r) : X x=0 ∧ deriv X x=0:=data.2.2.2.2 x (Or.inl (wall x (by by_contra! h;exact hx h)))
  have weakOn : ∀ᵐ x ∂volume,X x≠0 → receiverWeakFlankPoint φ hφ c δ V t x:=.of_forall (fun x nz=>by
    by_contra no
    have mem : x∈Ioo l r:=by by_contra h;exact nz (out x h).1
    exact exc ⟨x,mem_Icc_of_Ioo mem,left_ne_zero_of_mul nz,no⟩)
  have light:=weak V₀ n h0 kv w t ht deep c δ rp X out data.1 (cuts i hi).2.1.mul_right data.2.2.1
    (fun a b=>(cut a b).2.1) data.2.2.2.1 weakOn
  change macroFlankForm S Q X+(∫ x,(deriv (deriv X) x)^2)/4+η*(∫ x,(X x)^2)≤0 at light
  change macroFlankForm S Q X+4*ε*(∫ x,(deriv (deriv X) x)^2)≤ -η*(∫ x,(X x)^2)
  have bending : 0≤∫ x,(deriv (deriv X) x)^2:=integral_nonneg (fun x=>sq_nonneg _)
  linarith only [light,mul_le_mul_of_nonneg_right small bending]

end KS.Stability
