import KS.Stability.FiniteIntervals.HLActualShallowBroadMass
import KS.Stability.FiniteIntervals.HLReentryOrbitMass
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- Uniform broad first mass in the physical coordinates of the continuing
Galilean frame. Every raw center/time is admissible throughout this old tube. -/
theorem finite_HL_actual_shallow_physical_mass {κ j : ℝ} (hk : 0<κ)
    (hk₁ : κ≤1) (hj : (211/200:ℝ)*κ<j) :
    ∃ K Aseed : ℝ, 1≤K ∧ 1≤Aseed ∧ ∀ᶠ V : ℝ in atTop,
      let r := V^(-(1/3:ℝ))
      let h := r^4*V^j
      let M := (r^3)⁻¹
      let L := V^(κ/20)
      let k := K*L^(1/6:ℝ)
      let rad := k*L/2
      let rs := r/k
      ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch a b u v x₀ : ℝ),
      a≤b-h → 0<a-4*r^4 → x₀∈Ioo (u+4*h*M) (v-4*h*M) →
      (∀ s∈Icc (a-4*r^4) b,∀ z∈Icc (u-8*r) (v+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch s z|≤M) →
      let H := physicalKSGalileanHeight φ hφ p epoch
      H b x₀-twoFootEnvelopeIn (H b) h u v x₀≤h*M^2*V^(-κ) →
      ∃ q : ℝ, |q|≤M ∧
        let σ := V^(-κ)
        let D := h*σ/8
        let S := h*M*σ/8
        let X := x₀-q*(b-epoch)
        let F := physicalKSGalileanVelocity φ hφ (p+q) epoch
        ∀ t∈Icc (b-D) b,∀ z,|z-X|≤S →
          rs^5*(∫ x in z-rs*rad..z+rs*rad,(F t x)^2)≤1 := by
  obtain ⟨K,Aseed,K1,hA,rule⟩ := finite_HL_actual_shallow_broad_mass hk hk₁ hj
  refine ⟨K,Aseed,K1,hA,?_⟩
  filter_upwards [rule,eventually_ge_atTop (1:ℝ)] with V first hV
  intro r h M L k rad rs φ hφ p epoch a b u v x₀ oldtime past inside cap H shallow
  obtain ⟨q,hq,all⟩ := first φ hφ p epoch a b u v x₀ oldtime past inside cap shallow
  refine ⟨q,hq,?_⟩
  intro σ D S X F t ht z hz
  have vp := zero_lt_one.trans_le hV
  have rp : 0<r := Real.rpow_pos_of_pos vp _
  have lp : 0<L := Real.rpow_pos_of_pos vp _
  have kp : 0<k := mul_pos (zero_lt_one.trans_le K1) (Real.rpow_pos_of_pos lp _)
  have sp : 0<rs := div_pos rp kp
  let τ := (t-b)/rs^4
  let y := (z-X)/rs
  have time : b+rs^4*τ=t := by dsimp only [τ]; field_simp [sp.ne']; ring
  have loc : X+rs*y=z := by dsimp only [y]; field_simp [sp.ne']; ring
  have hτ : τ∈Icc (-(h*σ/(8*rs^4))) 0 := by
    have low : -(h*σ/(8*rs^4))=(-D)/rs^4 := by dsimp only [D]; ring
    rw [low]; exact ⟨(div_le_div_iff_of_pos_right (pow_pos sp 4)).mpr (by linarith only [ht.1]),div_nonpos_of_nonpos_of_nonneg (by linarith only [ht.2]) (pow_nonneg sp.le _)⟩
  have hy : y∈Icc (-(h*M*σ/(8*rs))) (h*M*σ/(8*rs)) := by
    have bound : h*M*σ/(8*rs)=S/rs := by dsimp only [S]; ring
    rw [bound,←neg_div]; exact ⟨(div_le_div_iff_of_pos_right sp).mpr (abs_le.mp hz).1,(div_le_div_iff_of_pos_right sp).mpr (abs_le.mp hz).2⟩
  have mass := (all τ hτ y hy).1
  have eq := finite_HL_reentry_orbit_mass φ hφ (p+q) epoch b X rs τ y rad sp
  rw [time,loc,show X+(p+q)*(b-epoch)=x₀+p*(b-epoch) by dsimp only [X]; ring] at eq
  exact eq.ge.trans mass
end KS.Stability
