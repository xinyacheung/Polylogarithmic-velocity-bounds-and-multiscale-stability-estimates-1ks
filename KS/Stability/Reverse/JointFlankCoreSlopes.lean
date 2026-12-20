import KS.Stability.PhysicalSpace.FlankJetComparison
import KS.Stability.Flanks.FlankProfileDerivativeSupport
import KS.Stability.PhysicalSpace.ActualReceivingPureFlankFullCell
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- A true matched-core normalized jet bound gives the reference
logarithmic slope at its own frequency. The constant is chosen before
the actual background, window, sampling scale and centre. -/
theorem reverse_joint_flank_core_slope {r₀ r₁ : ℝ} (h₀ : 0≤r₀) (h₁ : r₀<r₁)
    (hPos : 0<1-3*r₁^4/20) (B : ℝ) (hB : 1≤B) :
    ∃ C : ℝ,0≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (r : ℝ) (hr : 0<r) {K : ℝ},0<K → ∀ {t : ℝ},0<t →
      ∀ (x k ε : ℝ),0<k → 0≤ε → ε≤1 →
      let U := physicalKSHeightSlope φ hφ t
      let m := physicalTwoFlankCenter φ hφ r hr t
      let a := physicalTwoFlankAmplitude φ hφ r hr K t
      let v := fun y => (U y-m y)/a y
      let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
      |v x|≤2*B →
      (∀ n,1≤n → n≤4 → |iteratedDeriv n U x/a x|≤B*k^n) →
      (∀ n,1≤n → n≤4 → |iteratedDeriv n m x/a x|≤B*ε*k^n) →
      (∀ n,1≤n → n≤4 → |iteratedDeriv n a x/a x|≤ε*k^n) →
      |deriv (fun y => -(Real.log (w y))/2) x|≤C*k := by
  let L := min (1-3*r₁^4/20) (17/20)
  have Lp : 0<L := lt_min hPos (by norm_num)
  obtain ⟨C,c₀,hc⟩ := flankReferenceProfile_positive_derivatives_bounded h₀ h₁ 1 (by decide)
  let N : ℝ := (1+2*(16*17^3)+1)*B
  have Bp := zero_le_one.trans hB
  have Np : 0≤N := by dsimp [N]; positivity
  refine ⟨C*N/(2*L),by positivity,?_⟩
  intro φ hφ r hr K hK t ht x k ε hk hε hε₁ U m a v w hv hu hm ha
  have jets := physicalTwoFlank_normalizedSpatial_frozen_budget φ hφ r hr hK ht x k B ε hk hB hε hε₁ hv hu hm ha 1 (by decide) (by decide)
  have dv : |deriv v x|≤N*k := by simpa only [iteratedDeriv_one,pow_one] using jets.1
  let kl := physicalFlankKernel r hr.ne'
  let kr := physicalFlankKernel (-r) (neg_ne_zero.mpr hr.ne')
  have left := (physicalKSFlankSample_spatial_jets φ hφ kl (physicalFlankKernel_spec r hr.ne').1 ht 0).1
  have right := (physicalKSFlankSample_spatial_jets φ hφ kr (physicalFlankKernel_spec (-r) (neg_ne_zero.mpr hr.ne')).1 ht 0).1
  have cm : ContDiff ℝ (⊤ : ℕ∞) m := (left.add right).div_const 2
  have cb : ContDiff ℝ (⊤ : ℕ∞) (physicalTwoFlankHalfJump φ hφ r hr t) := (left.sub right).div_const 2
  have ca : ContDiff ℝ (⊤ : ℕ∞) a := contDiff_const.mul (flankAmplitudeFloor_contDiff.comp (cb.div_const K))
  have va : Differentiable ℝ v :=
    (((physicalKSHeightSlope_space_contDiff_four φ hφ ht).differentiable (by decide)).sub (cm.differentiable (by simp))).div
      (ca.differentiable (by simp)) (fun y => (hK.trans_le (physicalTwoFlankAmplitude_ge φ hφ r hr hK t y)).ne')
  let f := flankReferenceProfile r₀ r₁
  have df : Differentiable ℝ f := (flankReferenceProfile_contDiff r₀ r₁).differentiable (by simp)
  have wf : HasDerivAt w (deriv f (v x)*deriv v x) x := (df (v x)).hasDerivAt.comp x (va x).hasDerivAt
  have low : L≤w x := (physicalTwoFlankWeight_bounds φ hφ r hr K h₀ h₁ hPos t x).2.1
  have wp := Lp.trans_le low
  have dx := ((wf.log wp.ne').neg.div_const 2).deriv
  change deriv (fun y => -(Real.log (w y))/2) x= -((deriv f (v x)*deriv v x)/w x)/2 at dx
  rw [dx,abs_div,abs_neg,abs_div,abs_mul,abs_of_pos wp,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have ds : |deriv f (v x)|≤C := by simpa only [iteratedDeriv_one] using hc (v x)
  have H := mul_le_mul ds dv (abs_nonneg _) c₀
  calc
    _ ≤ (C*(N*k)/L)/2 := by gcongr
    _ = _ := by ring

end KS.Stability

