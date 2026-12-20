import KS.Stability.Reverse.JointFiniteStripPhase
import KS.Stability.Reverse.JointLocalWingSampleContrast
import KS.Stability.Reverse.JointActualSampleVariation
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- The measured physical shock parameters and phase share the finite parent box. -/
theorem reverse_joint_finite_sampled_phase :
    ∃ B≥(0:ℝ),∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (P Δ : ℝ→ℝ) {t k z c W R H r M D Z K speed : ℝ},
    0<t → 0<k → 0≤c → c≤W → 0<W → W≤R → R≤H → ∀ (rp : 0<r), c≤r → 2*r≤H →
    0≤M → 0≤D → 0≤Z → 0≤K →
    ∀ (Φ χ : ℝ→ℝ),Continuous Φ → ContDiff ℝ 1 χ → HasCompactSupport χ →
    (∀ x,χ x∈Icc (0:ℝ) 1) → (∀ x,|x-z|≤W → χ x=1) → (∀ x,R < |x-z| → χ x=0) →
    (∀ y,|Φ y|≤Z) → Integrable (fun y => |Φ y-(if y≤0 then 1 else -1)|) →
    let U := physicalKSHeightSlope φ hφ t
    let m := physicalTwoFlankCenter φ hφ r rp t z
    let a := physicalTwoFlankHalfJump φ hφ r rp t z
    let g := a-(K+D*(B/r))
    let Q := fun Y => ∫ x,χ x*(U x-m-a*Φ (k*(x-Y)))^2
    let C := a*(2*(2*M)+a*(Z+1))*k⁻¹*(∫ y,|Φ y-(if y≤0 then 1 else -1)|)
    let T := 2+∫ x,|deriv χ x|
    let E := (2*M+g)*c+D*T
    (∀ x,|x-z|≤H → |U x-speed|≤M) →
    ContinuousOn P (Icc (z-H) (z+H)) → (∀ x,c≤|x-z| → |x-z|≤H → HasDerivAt Δ (U x-P x) x) → (∀ x,c≤|x-z| → |x-z|≤H → |Δ x|≤D) →
    (∀ x∈Icc (z+c) (z+H),∀ y∈Icc (z+c) (z+H),|P y-P x|≤K) →
    (∀ x∈Icc (z-H) (z-c),∀ y∈Icc (z-H) (z-c),|P y-P x|≤K) →
    0<g → 2*C<4*a*(g*W-E) →
    (∃ ξ,∀ y,Q ξ≤Q y) ∧ ∀ ξ,Q ξ≤Q z → |ξ-z|<W ∧ 4*a*g*|ξ-z|≤4*a*E+2*C := by
  obtain ⟨B,hB,variation⟩ := reverse_joint_actual_sample_variation
  refine ⟨B,hB,?_⟩
  intro φ hφ P Δ t k z c W R H r M D Z K speed ht kp cp cW wp WR RH rp cr rH mp dp zp Kp Φ χ cf cw ck range flat off wave dint U m a g Q C T E cap pc du depth right left gp high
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
  have sampled := reverse_joint_actual_two_flank_height φ hφ rp ht (x:=z) (speed:=speed)
    (fun y hy => cap y (abs_le.mpr (by rcases hy with hl|hr
                                       · obtain ⟨l,u⟩ := hL y hl; constructor <;> linarith
                                       · obtain ⟨l,u⟩ := hR y hr; constructor <;> linarith)))
  have cap' (x : ℝ) (nz : χ x≠0) : |U x-m|≤2*M := by
    have near : |x-z|≤H := (le_of_not_gt (fun h => nz (off x h))).trans RH
    have tri := abs_sub (U x-speed) (m-speed)
    rw [sub_sub_sub_cancel_right] at tri
    linarith only [tri,cap x near,sampled.1]
  have positive : 0<a := by dsimp only [g] at gp; linarith only [gp,add_nonneg Kp (mul_nonneg dp (div_nonneg hB rp.le))]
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
  have lm : m+a=L := by dsimp only [m,a,physicalTwoFlankCenter,physicalTwoFlankHalfJump,L]; ring
  have rm : m-a=N := by dsimp only [m,a,physicalTwoFlankCenter,physicalTwoFlankHalfJump,N]; ring
  apply reverse_joint_finite_strip_phase φ hφ P Δ ht positive kp cp cW wp WR gp
    (show 0≤2*M by positivity) dp zp Φ χ cf cw ck range flat off wave dint cap' (pc.mono (Icc_subset_Icc (by linarith only [RH]) (by linarith only [RH]))) (fun x cx xR => du x cx (xR.trans RH)) (fun x cx xR => depth x cx (xR.trans RH))
  · intro x hx _
    have H := (abs_le.mp (P₂ x ⟨hx.1,by linarith [hx.2]⟩)).1
    dsimp only [g]; linarith only [H,rm]
  · intro x hx _
    have H := (abs_le.mp (P₁ x ⟨by linarith [hx.1],hx.2⟩)).2
    dsimp only [g]; linarith only [H,lm]
  · dsimp only [C,E,T] at high
    exact high
end KS.Stability

