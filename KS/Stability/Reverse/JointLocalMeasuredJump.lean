import KS.Stability.Reverse.JointFiniteSampledPhase
open Set MeasureTheory SchwartzMap
namespace KS.Stability

/-- True physical flank samples retain the signed gap of the two main
foot speeds, with the finite depth and one-sided rise errors shown. -/
theorem reverse_joint_local_measured_jump :
    ∃ B≥(0:ℝ),∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (P Δ : ℝ→ℝ) {t z c H r D K v w fee : ℝ}, 0<t → 0≤c → ∀ (rp : 0<r),
      c≤r → 2*r≤H → 0≤D → 0≤K →
    let U := physicalKSHeightSlope φ hφ t
    ContinuousOn P (Icc (z-H) (z+H)) →
    (∀ x,c≤|x-z| → |x-z|≤H → HasDerivAt Δ (U x-P x) x) →
    (∀ x,c≤|x-z| → |x-z|≤H → |Δ x|≤D) →
    (∀ x∈Icc (z+c) (z+H),∀ y∈Icc (z+c) (z+H),|P y-P x|≤K) →
    (∀ x∈Icc (z-H) (z-c),∀ y∈Icc (z-H) (z-c),|P y-P x|≤K) →
    v-fee≤P (z-c) → P (z+c)≤w+fee →
    (v-w)/2-fee-(K+D*(B/r))≤physicalTwoFlankHalfJump φ hφ r rp t z := by
  obtain ⟨B,hB,variation⟩ := reverse_joint_actual_sample_variation
  refine ⟨B,hB,?_⟩
  intro φ hφ P Δ t z c H r D K v w fee ht cp rp cr rH dp Kp U pc du depth right left vl wr
  let L := physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel r rp.ne') z) t
  let N := physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel (-r) (neg_ne_zero.mpr rp.ne')) z) t
  have hL : ∀ y,r⁻¹*(z-y)∈Icc (1:ℝ) 2 → y∈Icc (z-H) (z-c) := by
    intro y hy
    have A := mul_le_mul_of_nonneg_left hy.1 rp.le
    have B := mul_le_mul_of_nonneg_left hy.2 rp.le
    rw [←mul_assoc,mul_inv_cancel₀ rp.ne',one_mul] at A B
    constructor <;> linarith
  have hR : ∀ y,(-r)⁻¹*(z-y)∈Icc (1:ℝ) 2 → y∈Icc (z+c) (z+H) := by
    intro y hy
    have A := mul_le_mul_of_nonneg_left hy.1 rp.le
    have B := mul_le_mul_of_nonneg_left hy.2 rp.le
    rw [inv_neg,neg_mul,mul_neg,←mul_assoc,mul_inv_cancel₀ rp.ne',one_mul] at A B
    constructor <;> linarith
  have P₁ (x : ℝ) (hx : x∈Icc (z-H) (z-c)) : |L-P x|≤K+D*(B/r) := by

    have lr : z-H≤z-c := by linarith only [cr,rH,rp]
    have b := reverse_joint_local_wing_sample_contrast φ hφ P Δ ht lr rp.ne' dp Kp hL
      (pc.mono (Icc_subset_Icc le_rfl (by linarith only [cp,cr,rH,rp])))
      (fun y hy => du y (by rw [abs_of_nonpos (by linarith [hy.2] : y-z≤0)]; linarith [hy.2])
        (by rw [abs_of_nonpos (by linarith [hy.2] : y-z≤0)]; linarith [hy.1])) 
      (fun y hy => depth y (by rw [abs_of_nonpos (by linarith [hy.2] : y-z≤0)]; linarith [hy.2])
        (by rw [abs_of_nonpos (by linarith [hy.2] : y-z≤0)]; linarith [hy.1])) (fun y hy _ => left x hx y hy)
    exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by simpa only [abs_of_pos rp] using variation rp.ne' z (z-H) (z-c) lr) dp))
  have P₂ (x : ℝ) (hx : x∈Icc (z+c) (z+H)) : |N-P x|≤K+D*(B/r) := by
    have lr : z+c≤z+H := by linarith only [cr,rH,rp]
    have b := reverse_joint_local_wing_sample_contrast φ hφ P Δ ht lr (neg_ne_zero.mpr rp.ne') dp Kp hR
      (pc.mono (Icc_subset_Icc (by linarith only [cp,cr,rH,rp]) le_rfl))
      (fun y hy => du y (by rw [abs_of_nonneg (by linarith [hy.1] : 0≤y-z)]; linarith [hy.1])
        (by rw [abs_of_nonneg (by linarith [hy.1] : 0≤y-z)]; linarith [hy.2])) 
      (fun y hy => depth y (by rw [abs_of_nonneg (by linarith [hy.1] : 0≤y-z)]; linarith [hy.1])
        (by rw [abs_of_nonneg (by linarith [hy.1] : 0≤y-z)]; linarith [hy.2])) (fun y hy _ => right x hx y hy)
    exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by simpa only [abs_neg,abs_of_pos rp] using variation (neg_ne_zero.mpr rp.ne') z (z+c) (z+H) lr) dp))
  have Lb := (abs_le.mp (P₁ (z-c) ⟨by linarith only [cr,rH,rp],le_rfl⟩)).1
  have Rb := (abs_le.mp (P₂ (z+c) ⟨le_rfl,by linarith only [cr,rH,rp]⟩)).2
  change _≤(L-N)/2
  linarith only [Lb,Rb,vl,wr]

end KS.Stability
