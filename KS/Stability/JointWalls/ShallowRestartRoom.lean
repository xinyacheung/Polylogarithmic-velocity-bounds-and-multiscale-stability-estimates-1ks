import KS.Stability.JointWalls.ShallowEdgeWitness
import KS.Stability.FiniteIntervals.HLChildAmbientPowers
import KS.Stability.PhysicalSpace.ActualFiniteHLShallowFixedParentCap
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The existing stopping budget also pays the larger backward time and
spatial neighbourhood of the next genuinely smaller-amplitude child.
The site selected inside a clipped boundary cell may be displaced from its
grid centre. The following full protected region includes that displacement. -/
theorem joint_wall_shallow_restart_room {κ D N C c : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤D) (Np : 0≤N) (budget : 4+κ<D*(κ/2000)) (C1 : 1≤C) (cp : 0<c) (c1 : c≤1)
    (parent : let d:=min (1/4:ℝ) (c^4);∃ F η : ℝ,0<η ∧ KSLocalParentContraction C d (c*d^5) F η) :
    ∀ᶠ V : ℝ in atTop,
    let r := V^(-(1/3:ℝ))
    let j := D+4/3
    let h := r^4*V^j
    let M := (r^3)⁻¹
    let σ := V^(-κ)
    let v := V^(1-κ/2000)
    let rc := v^(-(1/3:ℝ))
    ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch a b l u x₀ G T W : ℝ),
    0≤T → 64*T≤h*σ → 0≤W → 256*W≤h*M*σ →
    |G-(x₀+p*(b-epoch))|≤W →
    a≤b-h → 0<a-4*r^4 → x₀∈Ioo (l+4*h*M) (u-4*h*M) →
    (∀ s∈Icc (a-4*r^4) b,∀ z∈Icc (l-8*r) (u+8*r),|physicalKSGalileanVelocity φ hφ p epoch s z|≤M) →
    let F:=physicalKSGalileanHeight φ hφ p epoch
    F b x₀-twoFootEnvelopeIn (F b) h l u x₀≤h*M^2*σ →
    0<b-T-(N*v^(D+2/3)+4*rc^4) ∧ ∃ q : ℝ,|q|≤M ∧
      ∀ s∈Icc (b-T-(N*v^(D+2/3)+4*rc^4)) b,
      ∀ x,|x-(G+(p+q)*(s-b))|≤4*W+N*v^(D+5/3)+8*rc →
      |physicalKSHeightSlope φ hφ s x-(p+q)|≤v := by
  have h₁ : (1-κ/2000)*(D+2/3)<D-κ := by nlinarith only [budget,hk]
  have h₂ : (1-κ/2000)*(D+5/3)<D+1-κ := by nlinarith only [budget,hk]
  have jcap : (211/200:ℝ)*κ<D+4/3 := by linarith only [hk₁,D1]
  filter_upwards [finite_HL_child_ambient_powers hk hk₁ D1 Np h₁ h₂,
    actual_finite_HL_shallow_child_cap_of_fixed_contraction hk hk₁ jcap C1 cp c1 parent] with V room shallowTube
  intro r j h M σ v rc φ hφ p epoch a b l u x₀ G T W tpos tgap wpos wgap off past recent inside cap F defect
  obtain ⟨V1,v1,rp,rc1,idv,small,time,space⟩ := room
  change N*v^(D+2/3)+4*rc^4≤h*σ/64 at time
  change N*v^(D+5/3)+8*rc≤h*M*σ/64 at space
  change V^(1-κ/1000)≤v at small
  obtain ⟨q,qcap,tubeBound⟩ := shallowTube φ hφ p epoch a b l u x₀ past recent inside cap defect
  have vp := zero_lt_one.trans_le V1
  have hp : 0<h := mul_pos (pow_pos (show 0<r from Real.rpow_pos_of_pos vp _) _) (Real.rpow_pos_of_pos vp _)
  have σle : σ≤1 := Real.rpow_le_one_of_one_le_of_nonpos V1 (neg_nonpos.mpr hk.le)
  have past0 : 0<a := by linarith only [recent,show 0≤r^4 by positivity]
  have early : 0<b-T-(N*v^(D+2/3)+4*rc^4) := by
    linarith only [past0,past,time,tgap,tpos,mul_le_of_le_one_right hp.le σle]
  refine ⟨early,q,qcap,?_⟩
  intro s hs x hx
  have t0 : b-h*σ/16≤s := by linarith only [hs.1,time,tgap,tpos]
  let z := x-(p+q)*(s-epoch)
  have diff : z-(x₀-q*(b-epoch))=(x-(G+(p+q)*(s-b)))+(G-(x₀+p*(b-epoch))) := by
    dsimp only [z];ring
  have near : |z-(x₀-q*(b-epoch))|≤h*M*σ/16 := by
    rw [diff]
    apply (abs_add_le ..).trans
    linarith only [hx,off,space,wgap,wpos]
  have H := tubeBound s ⟨t0,hs.2⟩ z near
  exact (by simpa only [physicalKSGalileanVelocity,z,sub_add_cancel] using H :
    |physicalKSHeightSlope φ hφ s x-(p+q)|≤V^(1-κ/1000)).trans small
end KS.Stability