import KS.Stability.JointWalls.LocalizedNetSlice
import KS.Stability.FiniteIntervals.HLReceiverSpectralCriterion
import KS.Stability.FiniteIntervals.HLUpwardDepthMargin
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Uniform amplitude cutoff for the centered curvature criterion and its
entire forward observation collar. -/
theorem joint_wall_curvature_cutoff {α κ d E : ℝ} (ha : 0<α) (hd : 0≤d)
    (he : 0<4/3-α-2*κ) (ep : 0≤E) :
    ∃ m : ℝ,1<m ∧ ∀ V,m≤V → let η:=V^(4/3-α-2*κ)/512
      0<η ∧ 4*V/η≤4*V^d*V ∧ 4-V^(4/3-α-2*κ)/256+E*V^(-2/3-α)≤ -η := by
  obtain ⟨m,hm,margin⟩:=finite_HL_upward_depth_margin ha he E ep
  refine ⟨m,hm,?_⟩
  intro V high η
  let q:=(4/3:ℝ)-α-2*κ
  let b:=V^(q/4)/8
  have v1:=hm.le.trans high
  have vp:=zero_lt_one.trans_le v1
  have h:= (margin V high).2
  change b^4+4-V^q/256+E*V^(-2/3-α)≤ -V^q/512 at h
  have fee:=mul_nonneg ep (Real.rpow_nonneg vp.le (-2/3-α))
  have one : 1≤η:=by dsimp only [η];change 1≤V^q/512;linarith only [h,fee,show 0≤b^4 by positivity]
  refine ⟨zero_lt_one.trans_le one,?_,?_⟩
  · have cut:=div_le_self (show 0≤4*V by positivity) one
    exact cut.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow v1 hd)) vp.le])
  · change 4-V^q/256+E*V^(-2/3-α)≤ -(V^q/512)
    linarith only [h,show 0≤b^4 by positivity]

/-- Every mesh cell uses the inherited conjugated terminal datum and
its own actual adjoint trajectory for all three terms. -/
theorem joint_wall_localized_grid_net {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {A : ℕ→ℝ} {n : ℕ} {d α κ : ℝ} (w : JointWallPhysicalReceiverWindow φ hφ A n d α)
    (G : JointWallPhysicalReceiverGrid w) (i : Fin G.n) (g : CellL2)
    {η E₀ : ℝ} (amp : ∀ i : Fin (n+1),1≤A i.val) (ep : 0<η)
    (collar : 4*(A n)/η≤4*(A n)^d*(A n))
    (depth : 4-(A n)^(4/3-α-2*κ)/256+E₀*(A n)^(-2/3-α)≤ -η) :
    let V:=A n
    let j:=fun k=>(w.history k).layer
    let U:=G.U i
    let T:=(G.T i).val
    let s:=G.t i.castSucc
    let Bb:=ancestorPhysical (jointWallPhysicalAncestor j (s+T)) (U.l+U.v*T) (U.d+U.e*T)
    let W:=U.V (ancestorExp (-Bb) g)
    ∀ᵐ r ∂volume.restrict (Ioo 0 T),
      let t:=s+T-r
      let l:=U.l+U.v*(T-r)
      let b:=U.d+U.e*(T-r)
      let Y:=fun x=>Real.exp (∑ k,(j k).observe 0 0 x t)*((Real.sqrt b)⁻¹*jetRep (W.ageCurvature r) ((x-l)/b))
      let D:=fun x=>∫ u in x..x+4*V/η,(deriv (deriv (physicalKSHeightSlope φ hφ t)) u)^2
      let F:=hLCellSpectralForms j U g V α κ E₀ r
      F.2≤(8*V/η^2)*((∫ x in l..l+b,D x*(Y x)^2)-(η^3/(16*V))*F.1)-(∫ x,(deriv (deriv Y) x)^2)/4 := by
  intro V j U T s Bb W
  have incl : Ioo (0:ℝ) T⊆Ioc 0 T:=Ioo_subset_Ioc_self
  have jets:=ae_mono (Measure.restrict_mono_set (μ:=volume) incl) W.toCurvaturePath.zero_trace_jet
  filter_upwards [jets,ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=T))] with r jr hr
  intro t l b Y D F
  have node (v : Fin (G.n+1)) : G.t v∈Icc w.a w.b:=by
    rw [←G.first,←G.last];exact ⟨G.ord (Fin.zero_le _),G.ord (Fin.le_last _)⟩
  have rev : T-r∈Icc (0:ℝ) T:=⟨sub_nonneg.mpr hr.2.le,sub_le_self _ hr.1.le⟩
  have ht : t∈Icc w.a w.b:=by
    have H:=(node i.succ).2
    rw [←G.clock i] at H
    change s+T≤w.b at H
    have first : w.a≤s:=(node i.castSucc).1
    change w.a≤s+T-r ∧ s+T-r≤w.b
    constructor <;> linarith only [first,H,rev.1,rev.2]
  have chart:=G.charts i (T-r) rev
  have left : w.L t=l:=by simpa only [t,l,s,T,U,add_sub_assoc] using chart.1
  have width : w.D t=b:=by simpa only [t,b,s,T,U,add_sub_assoc] using chart.2
  have pay:=joint_wall_localized_net_slice w amp ht ep collar depth jr
  dsimp only at pay
  rw [left,width] at pay
  let C:=∫ x,(deriv (deriv Y) x)^2
  let E:=F.1
  let net:=fun v : ℝ=>(∫ x,deriv (physicalKSHeightSlope φ hφ t) x*(Y x)^2)/2-v-
    (∫ x,(∑ k,(j k).θ*(deriv ((j k).bareObservation 0 0 t) x)^2)*(Y x)^2)/8-
    ((∫ x,(∑ k,(j k).θ/2*((j k).observedGeometry 0 0 t x))*(Y x)^2)-
      (∫ x,((j (Fin.last n)).θ/2*((j (Fin.last n)).observedGeometry 0 0 t x))*(Y x)^2))+
    (4-V^(4/3-α-2*κ)/256+E₀*V^(-2/3-α))*E
  let cap:=(8*V/η^2)*((∫ x in l..l+b,D x*(Y x)^2)-(η^3/(16*V))*E)-C/4
  change net (C/4)≤cap at pay
  change net ((1/4:ℝ)*C)≤cap
  rwa [show (1/4:ℝ)*C=C/4 by ring]
end KS.Stability