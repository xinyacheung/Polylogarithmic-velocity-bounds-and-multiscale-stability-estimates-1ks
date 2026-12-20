import KS.Stability.PhysicalSpace.ActualFiniteHLShallowFixedParentCap
import KS.Stability.JointWalls.StoppedBlock
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The Galilean shallow terminal estimate controls the entire moving,
clipped physical child used in the stopped-grid estimate. Its centre travels
with the selected velocity from the original physical terminal point. -/
theorem joint_wall_shallow_physical_tube {κ j C c : ℝ} (hk : 0<κ)
    (hk₁ : κ≤1) (hj : (211/200:ℝ)*κ<j) (C1 : 1≤C) (cp : 0<c) (c1 : c≤1)
    (parent : let d:=min (1/4:ℝ) (c^4);∃ F η : ℝ,0<η ∧ KSLocalParentContraction C d (c*d^5) F η) :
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
  filter_upwards [actual_finite_HL_shallow_child_cap_of_fixed_contraction hk hk₁ hj C1 cp c1 parent,eventually_ge_atTop (1:ℝ)] with V localized hV
  intro r h M σ φ hφ p epoch a b u v x₀ ct cx L D T W X ht ht' hx hx' past interior inside protect ambient H shallow
  have vp := zero_lt_one.trans_le hV
  have rp : 0<r := Real.rpow_pos_of_pos vp _
  have eqM : M=V := by
    dsimp only [M,r]
    rw [←Real.rpow_natCast (V^(-(1/3:ℝ))) 3,←Real.rpow_mul vp.le]
    norm_num
    rw [Real.rpow_neg_one,inv_inv]
  have sp : 0<σ := Real.rpow_pos_of_pos vp _
  have hp : 0<h := mul_pos (pow_pos rp _) (Real.rpow_pos_of_pos vp _)
  have mpos : 0<M := eqM.symm ▸ vp
  have tcap : T≤h*σ/16 := by
    dsimp only [T]
    nlinarith only [mul_le_mul_of_nonneg_right ht' (mul_pos hp sp).le]
  have wcap : 3*W≤h*M*σ/16 := by
    dsimp only [W]
    nlinarith only [mul_le_mul_of_nonneg_right hx' (mul_pos (mul_pos hp mpos) sp).le]
  obtain ⟨q,qcap,tube⟩ := localized φ hφ p epoch a b u v x₀ past interior inside protect shallow
  refine ⟨q,qcap.trans eqM.le,?_⟩
  intro center
  constructor
  · intro s hs x xmem
    have low := (le_max_right (L s) (center s-3*W)).trans xmem.1
    have up := xmem.2.trans (min_le_right (L s+D s) (center s+3*W))
    let z := x-(p+q)*(s-epoch)
    have dist : z-(x₀-q*(b-epoch))=x-center s := by dsimp only [z,center,X];ring
    have realTube := tube s ⟨by linarith only [hs.1,tcap],hs.2⟩ z (by
      rw [dist]
      exact (abs_le.mpr ⟨by linarith only [low],by linarith only [up]⟩).trans wcap)
    simpa only [physicalKSGalileanVelocity,z,sub_add_cancel] using realTube
  · intro s hs x xs
    have heq : physicalKSHeightSlope φ hφ s x-(p+q)=(physicalKSHeightSlope φ hφ s x-p)-q := by ring
    rw [heq]
    apply (abs_sub _ _).trans
    linarith only [ambient s hs x xs,qcap,eqM]
end KS.Stability