import KS.Stability.Localization.TrueParentContraction
import KS.Stability.PhysicalSpace.ActualFiniteHLShallowFixedParentCap
import KS.Stability.JointWalls.ShallowPhysicalTube
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- The fixed physical reentry parameters chosen in round 1413 can now be
supplied uniformly to each stopped-window consumer. -/
theorem local_true_fixed_parent_contraction :
    ∃ C c : ℝ,1≤C ∧ 0<c ∧ c≤1 ∧
      let d := min (1/4:ℝ) (c^4)
      ∃ F η : ℝ,0<η ∧ KSLocalParentContraction C d (c*d^5) F η := by
  obtain ⟨C,c,c1,cp,cu,contraction⟩ := local_true_parent_contraction
  refine ⟨C,c,c1,cp,cu,?_⟩
  let d := min (1/4:ℝ) (c^4)
  have dp : 0<d := lt_min (by norm_num) (pow_pos cp 4)
  have d1 : d<1 := (min_le_left ..).trans_lt (by norm_num)
  obtain ⟨F,η,_,ep,rule⟩ := contraction d dp d1
  exact ⟨F,η,ep,rule⟩
/-- The actual finite-parent rule yields the true shallow child cap over a
whole positive-width tube. The physical geometry, parent cap and measured
height deficit are the only hypotheses on the solution. -/
theorem finite_HL_true_shallow_child_tube {κ j : ℝ} (hk : 0<κ)
    (hk₁ : κ≤1) (hj : (211/200:ℝ)*κ<j) :
    ∀ᶠ V : ℝ in atTop,
      let r := V^(-(1/3:ℝ))
      let h := r^4*V^j
      let M := (r^3)⁻¹
      let σ := V^(-κ)
      ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch a b u v x₀ : ℝ),
      a≤b-h → 0<a-4*r^4 → x₀∈Ioo (u+4*h*M) (v-4*h*M) →
      (∀ s∈Icc (a-4*r^4) b,∀ z∈Icc (u-8*r) (v+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch s z|≤M) →
      let H := physicalKSGalileanHeight φ hφ p epoch
      H b x₀-twoFootEnvelopeIn (H b) h u v x₀≤h*M^2*σ →
      ∃ q : ℝ, |q|≤M ∧
        ∀ s∈Icc (b-h*σ/16) b,∀ z,|z-(x₀-q*(b-epoch))|≤h*M*σ/16 →
        |physicalKSGalileanVelocity φ hφ (p+q) epoch s z|≤V^(1-κ/1000) := by
  obtain ⟨C,c,c1,cp,cu,fixed⟩ := local_true_fixed_parent_contraction
  exact actual_finite_HL_shallow_child_cap_of_fixed_contraction hk hk₁ hj c1 cp cu fixed
/-- In laboratory coordinates the same H4 estimate controls the clipped
moving window used by the true wall and grid estimates. -/
theorem finite_HL_true_clipped_shallow_child_tube {κ j : ℝ} (hk : 0<κ)
    (hk₁ : κ≤1) (hj : (211/200:ℝ)*κ<j) :
    ∀ᶠ V : ℝ in atTop,
    let r := V^(-(1/3:ℝ))
    let h := r^4*V^j
    let M := (r^3)⁻¹
    let σ := V^(-κ)
    ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch a b u v x₀ ct cx : ℝ) (L D : ℝ → ℝ),
    let T := ct*h*σ
    let W := cx*h*M*σ
    let X := x₀+p*(b-epoch)
    0<ct → 16*ct≤1 → 0<cx → 48*cx≤1 →
    a≤b-h → 0<a-4*r^4 → x₀∈Ioo (u+4*h*M) (v-4*h*M) →
    (∀ s∈Icc (a-4*r^4) b,∀ z∈Icc (u-8*r) (v+8*r),|physicalKSGalileanVelocity φ hφ p epoch s z|≤M) →
    (∀ s∈Icc (b-T) b,∀ x∈Icc (L s) (L s+D s),|physicalKSHeightSlope φ hφ s x-p|≤M) →
    let H:=physicalKSGalileanHeight φ hφ p epoch
    H b x₀-twoFootEnvelopeIn (H b) h u v x₀≤h*M^2*σ →
    ∃ q : ℝ,|q|≤V ∧ let center := fun s=>X+(p+q)*(s-b)
      (∀ s∈Icc (b-T) b,∀ x∈Icc (max (L s) (center s-3*W)) (min (L s+D s) (center s+3*W)),
        |physicalKSHeightSlope φ hφ s x-(p+q)|≤V^(1-κ/1000)) ∧
      (∀ s∈Icc (b-T) b,∀ x∈Icc (L s) (L s+D s),|physicalKSHeightSlope φ hφ s x-(p+q)|≤2*V) := by
  obtain ⟨C,c,c1,cp,cu,fixed⟩ := local_true_fixed_parent_contraction
  exact joint_wall_shallow_physical_tube hk hk₁ hj c1 cp cu fixed
end KS.Stability
