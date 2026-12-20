import KS.Stability.FiniteIntervals.HLReentryPhysicalStep
open Set MeasureTheory SchwartzMap Finset
namespace KS.Stability
/-- Uniform local finite-parent contractions on one true moving-frame orbit
propagate the initial broad mass to every remaining point. Time and side
erosions sum only over the preceding levels, including their first and last. -/
theorem finite_HL_reentry_physical_iteration (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch b X Dtime S d l : ℝ) (r B T W A : ℕ→ℝ) (n : ℕ)
    (dp : 0<d) (rp : ∀ i,0<r i) (_tp : ∀ i,0≤T i) (_wp : ∀ i,0≤W i)
    (nextR : ∀ i,r (i+1)=r i/d) (nextB : ∀ i,B (i+1)=d*l*B i) :
    let V := physicalKSGalileanVelocity φ hφ p epoch
    let time := fun i : ℕ => ∑ j∈range i,(r j)^4*T j
    let side := fun i : ℕ => ∑ j∈range i,r j*W j
    let valid := fun (i : ℕ) (s z : ℝ) => s∈Icc (b-Dtime+time i) b ∧ |z-X|≤S-side i
    let mass := fun (i : ℕ) (s z : ℝ) => (r i)^5*(∫ x in z-r i*B i..z+r i*B i,(V s x)^2)≤1
    let U := fun (i : ℕ) (s z : ℝ) => physicalKSNormalizedVelocity φ hφ p s (z+p*(s-epoch)) (r i)
    (∀ s z,valid 0 s z → mass 0 s z) →
    (∀ i<n,∀ s z,valid (i+1) s z → ∀ τ∈Icc (-(T i)) 0,∀ y∈Icc (-(W i)) (W i),
      |U i s z τ y|≤A i ∧ |iteratedDeriv 2 (U i s z τ) y|≤A i) →
    (∀ i<n,∀ s z,valid (i+1) s z →
      (∀ τ∈Icc (-(T i)) 0,∀ y∈Icc (-(W i)) (W i),(∫ x in y-B i..y+B i,(U i s z τ x)^2)≤1) →
      (∀ τ∈Icc (-(T i)) 0,∀ y∈Icc (-(W i)) (W i),|U i s z τ y|≤A i ∧ |iteratedDeriv 2 (U i s z τ) y|≤A i) →
      (∫ x in -(l*B i)..l*B i,(U i s z 0 x)^2)≤d^5) →
    ∀ i≤n,∀ s z,valid i s z → mass i s z := by
  intro V time side valid mass U first jets terminal i
  induction i with
  | zero => intro _; exact first
  | succ i ih =>
    intro upto s z point
    have old := ih (Nat.le_of_succ_le upto)
    have less : i<n := upto
    change s∈Icc (b-Dtime+time (i+1)) b ∧ |z-X|≤S-side (i+1) at point
    have tadd : time (i+1)=time i+(r i)^4*T i := sum_range_succ ..
    have sadd : side (i+1)=side i+r i*W i := sum_range_succ ..
    have children (τ : ℝ) (hτ : τ∈Icc (-(T i)) 0) (y : ℝ) (hy : y∈Icc (-(W i)) (W i)) :
        valid i (s+(r i)^4*τ) (z+r i*y) := by
      have tlo := mul_le_mul_of_nonneg_left hτ.1 (pow_nonneg (rp i).le 4)
      have thi := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (rp i).le 4) hτ.2
      have below := point.1.1; rw [tadd] at below
      have xbd := point.2; rw [sadd] at xbd
      have dist : |z+r i*y-X|≤|z-X|+r i*W i := by
        rw [show z+r i*y-X=(z-X)+r i*y by ring]
        apply (abs_add_le ..).trans
        rw [abs_mul,abs_of_pos (rp i)]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (abs_le.mpr hy) (rp i).le) _
      exact ⟨⟨by linarith only [below,tlo],by linarith only [point.1.2,thi]⟩,by linarith only [dist,xbd]⟩
    have pay := finite_HL_reentry_physical_step φ hφ p epoch s z (r i) d (B i) l (T i) (W i) (A i)
      (rp i) dp (fun τ hτ y hy => old _ _ (children τ hτ y hy)) (jets i less s z point) (terminal i less s z point)
    change (r (i+1))^5*(∫ x in z-r (i+1)*B (i+1)..z+r (i+1)*B (i+1),(V s x)^2)≤1
    rw [nextR,nextB]; exact pay
end KS.Stability
