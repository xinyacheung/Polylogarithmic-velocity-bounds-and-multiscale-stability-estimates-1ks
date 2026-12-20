import KS.Stability.JointWalls.TestLocalizedCompression
import KS.Stability.Reverse.CanonicalWeightedMass
import KS.Stability.Reverse.GeometryReserves
import KS.Stability.FiniteIntervals.HLReceiverPointData
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Full clamped physical slice: the negative depth potential pays the
background curvature threshold against the same test. Bending remains
on the favorable side with its full coefficient. -/
theorem joint_wall_localized_net_slice {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {A : ℕ→ℝ} {n : ℕ} {d α κ : ℝ} (w : JointWallPhysicalReceiverWindow φ hφ A n d α)
    {t η E₀ : ℝ} (amp : ∀ i : Fin (n+1),1≤A i.val) (ht : t∈Icc w.a w.b) (ep : 0<η)
    (collar : 4*(A n)/η≤4*(A n)^d*(A n))
    (depth : 4-(A n)^(4/3-α-2*κ)/256+E₀*(A n)^(-2/3-α)≤ -η)
    {p dp z : CellL2} (H : CellZeroTraceJet p dp z) :
    let V:=A n
    let l:=w.L t
    let b:=w.D t
    let U:=physicalKSHeightSlope φ hφ t
    let j:=fun i=>(w.history i).layer
    let Y:=fun x=>Real.exp (∑ i,(j i).observe 0 0 x t)*((Real.sqrt b)⁻¹*jetRep z ((x-l)/b))
    let E:=roughCellPair (fun y=>Real.exp (2*∑ i,(j i).observe 0 0 (l+b*y) t)) p p
    let C:=∫ x,(deriv (deriv Y) x)^2
    let D:=fun x=>∫ u in x..x+4*V/η,(deriv (deriv U) u)^2
    let M:=∫ x in l..l+b,D x*(Y x)^2
    let Δ:=fun x=>∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
    let G:=fun x=>∑ i,(j i).θ/2*((j i).observedGeometry 0 0 t x)
    let G₀:=fun x=>(j (Fin.last n)).θ/2*((j (Fin.last n)).observedGeometry 0 0 t x)
    (∫ x,deriv U x*(Y x)^2)/2-C/4-(∫ x,Δ x*(Y x)^2)/8-
      ((∫ x,G x*(Y x)^2)-(∫ x,G₀ x*(Y x)^2))+
      (4-V^(4/3-α-2*κ)/256+E₀*V^(-2/3-α))*E≤
      (8*V/η^2)*(M-(η^3/(16*V))*E)-C/4 := by
  intro V l b U j Y E C D M Δ G G₀
  have v1 : 1≤V:=amp (Fin.last n)
  have vp:=zero_lt_one.trans_le v1
  have tp:=w.start.trans_le ht.1
  have wp:=w.wide t ht
  have point (k) (x : ℝ) (hx : x∈Icc l (l+b)):=finite_HL_receiver_point_data (w.history k) (amp k)
    (w.time k ht) (x:=x) (w.space k t ht x hx)
  have clock (k) : t∈Icc (j k).a (j k).b:=(point k l ⟨le_rfl,le_add_of_nonneg_right wp.le⟩).1
  have room (k x) (hx : x∈Icc l (l+b)) : x+0*(t-0)-(j k).speed*(t-(j k).epoch)∈
      Ioo ((j k).u+4*(j k).age*((j k).L:ℝ)) ((j k).v-4*(j k).age*((j k).L:ℝ)) := by
    have old:=(point k x hx).2.1
    have rad:=mul_nonneg (j k).hAge.le ((j k).L.property)
    simp only [zero_mul,add_zero]
    change x-(j k).speed*(t-(j k).epoch)∈Ioo ((j k).u+8*(j k).age*((j k).L:ℝ)) ((j k).v-8*(j k).age*((j k).L:ℝ)) at old
    have a48 : 4*(j k).age*((j k).L:ℝ)≤8*(j k).age*((j k).L:ℝ):=by
      rw [mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) rad
    exact ⟨(add_le_add (le_refl _) a48).trans_lt old.1,old.2.trans_le (sub_le_sub_left a48 _)⟩
  obtain ⟨B,hB,_,Z,HZ⟩:=reverse_actual_weighted_zero_jet j H t l b tp wp clock room
  have eqY:=reverse_canonical_conjugated_field j (zero_trace_jet_C1 H) B HZ t l b wp hB
  have cy : Continuous Y:=by
    change Continuous (fun x=>Real.exp (∑ i,(j i).observe 0 0 x t)*((Real.sqrt b)⁻¹*jetRep z ((x-l)/b)))
    rw [←eqY]
    exact continuous_const.mul (HZ.regular.continuous.comp ((continuous_id.sub continuous_const).div_const b))
  obtain ⟨ymem,out,mass⟩:=reverse_canonical_weighted_mass j H t l b tp wp clock room
  change MemLp Y 2 volume at ymem
  have yl : Y l=0:=by
    change _*(_*jetRep z ((l-l)/b))=0
    rw [sub_self,zero_div,((zero_trace_jet_C1 H).outside 0 (Or.inl le_rfl)).1,mul_zero,mul_zero]
  have off (x : ℝ) (hx : x∉Ioc l (l+b)) : Y x=0:=by
    by_cases inwall : x∈Icc l (l+b)
    · have eq : x=l:=le_antisymm (le_of_not_gt (fun gt=>hx ⟨gt,inwall.2⟩)) inwall.1
      rwa [eq]
    · exact out x inwall
  have fix (F : ℝ→ℝ) : (∫ x in l..l+b,F x*(Y x)^2)=∫ x,F x*(Y x)^2:=by
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro x hx
    by_contra h
    exact hx (by simp [off x h])
  have norm : (∫ x,(Y x)^2)=E:=by simpa only [one_mul] using mass (fun _=>1)
  have mnorm : (∫ x in l..l+b,(Y x)^2)=E:=by simpa only [one_mul,norm] using fix (fun _=>1)
  have charge:=joint_wall_test_localized_compression w v1 ht ep collar Y cy
  change (∫ x in l..l+b,deriv U x*(Y x)^2)/2≤η/2*(∫ x in l..l+b,(Y x)^2)+(8*V/η^2)*M at charge
  rw [fix (deriv U),mnorm] at charge
  have θ (i) : 0≤(j i).θ:=by rw [show (j i).θ=(A i.val)^(-2/3-α) from (w.history i).weight];exact Real.rpow_nonneg (zero_le_one.trans (amp i)) _
  obtain ⟨geo,delta⟩:=reverse_geometry_reserves j (Fin.last n) t clock θ Y ymem
  change 0≤(∫ x,G x*(Y x)^2)-(∫ x,G₀ x*(Y x)^2) at geo
  change 0≤∫ x,Δ x*(Y x)^2 at delta
  have en : 0≤E:=norm ▸ integral_nonneg (fun _=>sq_nonneg _)
  have paid:=mul_le_mul_of_nonneg_right depth en
  change (4-V^(4/3-α-2*κ)/256+E₀*V^(-2/3-α))*E≤ -η*E at paid
  have cancel : 8*V/η^2*(η^3/(16*V))=η/2:=by field_simp;ring
  rw [mul_sub,←mul_assoc,cancel]
  linarith only [charge,geo,delta,paid]
end KS.Stability