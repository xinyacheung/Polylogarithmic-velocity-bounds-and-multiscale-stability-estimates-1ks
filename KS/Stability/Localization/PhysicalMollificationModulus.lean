import KS.Stability.Localization.TranslatedKernel
import KS.Stability.Localization.FixedKernelSpatialPair
import KS.Stability.Localization.FixedKernelPhysicalTime
open Set MeasureTheory SchwartzMap Filter
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Fixed-band physical mollifications on a common interior box have a
uniform space/time modulus from the slice mass and PDE alone. -/
theorem local_physical_mollification_modulus (k : ℝ → ℝ) (l : ℝ) (hl : 0<l) (small : 2*l<1/2)
    (ck : ContDiff ℝ 4 k) (supp : Function.support k⊆Ioo l (2*l)) :
    ∃ D : ℝ,0≤D ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch x₀ r L a b M : ℝ),0<L → a≤b → (∀ t∈Icc a b,0<epoch+r^4*(L*t)) →
      |(L^3)⁻¹|≤1 → |r^2/L|≤1 →
      let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
      let S := fun t c => ∫ y in (-1:ℝ)..1,k (y-c)*U t y
      (∀ t∈Icc a b,(∫ y in (-1:ℝ)..1,(U t y)^2)≤M) →
      ∀ t∈Icc a b,∀ s∈Icc a b,∀ c∈Icc (-(1/2):ℝ) (1/2),∀ e∈Icc (-(1/2):ℝ) (1/2),
        |S t c|≤D*(2+M) ∧ |S t c-S s e|≤3*D*(2+M)*(|t-s|+|c-e|) := by
  obtain ⟨D,hd,J⟩ := local_translated_kernel k l hl small ck supp
  refine ⟨D,hd,?_⟩
  intro φ hφ p epoch x₀ r L a b M lp ab pos nv ep U S mass t ht s hs c hc e he
  have abox : (-1:ℝ)≤1 := by norm_num
  have cu (v : ℝ) (hv : v∈Icc a b) : Continuous (U v) :=
    (finiteProtectedHLSlowVelocity_space_smooth φ hφ (p:=p) (x₀:=x₀) (pos v hv)).continuous
  have pm : 0≤M := (intervalIntegral.integral_nonneg abox (fun _ _ => sq_nonneg _)).trans (mass t ht)
  have vs (v : ℝ) : Continuous (fun y => k (y-v)) := ck.continuous.comp (continuous_id.sub continuous_const)
  have size := local_fixed_kernel_spatial_pair (U t) (fun y => k (y-c)) (fun _ => 0) D M (cu t ht).continuousOn
    (vs c) continuous_const hd (fun y hy => by simpa only [sub_zero,iteratedDeriv_zero] using (J c hc).2.1 0 (by decide) y hy) (mass t ht)
  refine ⟨by simpa only [S,zero_mul,intervalIntegral.integral_zero,sub_zero] using size,?_⟩
  have shift (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) : |k (y-c)-k (y-e)|≤D*|c-e| := by
    let V := Icc (-(1/2):ℝ) (1/2)
    have der (z : ℝ) (_ : z∈V) : HasDerivWithinAt (fun m => k (y-m)) (-(deriv k (y-z))) V z := by
      have K := (ck.differentiable (by norm_num) (y-z)).hasDerivAt
      simpa only [Function.comp_def,mul_neg_one] using (K.comp z ((hasDerivAt_id z).const_sub y)).hasDerivWithinAt
    have B (z : ℝ) (hz : z∈V) : ‖-(deriv k (y-z))‖≤D := by
      simpa only [Real.norm_eq_abs,abs_neg,iteratedDeriv_one] using (J z hz).2.1 1 (by decide) y hy
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le der B (convex_Icc ..) he hc
  have space := local_fixed_kernel_spatial_pair (U s) (fun y => k (y-c)) (fun y => k (y-e))
    (D*|c-e|) M (cu s hs).continuousOn (vs c) (vs e) (mul_nonneg hd (abs_nonneg _)) shift (mass s hs)
  have time (v w : ℝ) (hv : v∈Icc a b) (hw : w∈Icc a b) (vw : v≤w) :
      |S w c-S v c|≤(w-v)*(3*D*(2+M)) := by
    have sub := Icc_subset_Icc hv.1 hw.2
    have P := local_fixed_kernel_physical_time φ hφ p epoch x₀ r L v w lp vw (fun x hx => pos x (sub hx))
      (fun i y => iteratedDeriv i k (y-c)) D M hd (J c hc).1 (J c hc).2.1 (fun i hi y _ => (J c hc).2.2.1 i hi y) (J c hc).2.2.2 nv ep (fun x hx => mass x (sub hx))
    have ips x (hx : x∈Icc a b) : IntervalIntegrable (fun y => k (y-c)*U x y) volume (-1) 1 :=
      ((vs c).mul (cu x hx)).intervalIntegrable _ _
    dsimp only [S]
    rw [←intervalIntegral.integral_sub (ips w hw) (ips v hv)]
    simp only [iteratedDeriv_zero] at P
    exact P
  have T : |S t c-S s c|≤|t-s| *(3*D*(2+M)) := by
    rcases le_total s t with h|h
    · simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using time s t hs ht h
    · rw [abs_sub_comm (S t c),abs_sub_comm t,abs_of_nonneg (sub_nonneg.mpr h)]
      exact time t s ht hs h
  change |S s c-S s e|≤D*|c-e| *(2+M) at space
  calc _≤|S t c-S s c|+|S s c-S s e| := abs_sub_le .. 
       _≤_ := by nlinarith only [T,space,mul_nonneg (mul_nonneg hd (abs_nonneg (c-e))) (show 0≤2+M by linarith)]
end KS.Stability

