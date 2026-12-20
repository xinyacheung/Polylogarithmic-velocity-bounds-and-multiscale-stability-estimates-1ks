import KS.Stability.Clamped.ReverseNormalizedPhysicalJet
import KS.Stability.Clamped.ExponentialReturnTime
import KS.Stability.JointWalls.WallTransferActualJets

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
  {s left d v M : ℝ} {f : CellL2}
  (W : ReverseClampedEvolution φ hφ s (affineWall T left v)
    (ContinuousMap.const (TimeInterval T) d) v 0 M f)

/-- Physical-time return to the SAME unweighted derivatives. The normalized
exponential is retained on every term. The reserved graph is consumed ONCE;
the factor 13 bounds all three returned costs together. -/
theorem reverse_normalized_physical_return (hs : 0<s) (hd : 0<d)
    (β offset k : ℝ) (hk : 1≤k) (hβ : |β|≤d*k)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      |physicalKSHeightSlope φ hφ (s+t.val)
        (affineWall T left v t+d*y.val)-v|≤k^3) :
    let θ := projIcc 0 T.val T.property
    let Z₀ := timeReflection T.val (timeExtend W.ageCurvature)
    let p := fun r => Real.exp (-offset) • cellExp β (W.physicalPath (θ r))
    let dp := fun r => Real.exp (-offset) • cellExp β (cellVolterra (Z₀ r))
    let z := fun r => Real.exp (-offset) • cellExp β (Z₀ r)
    (∫ r,(d⁻¹^4*‖z r‖^2+d⁻¹^2*‖dp r‖^2+k^4*‖p r‖^2) ∂timeMeasure T) ≤
      13*(‖Real.exp (-offset) • cellExp β f‖^2*
        Real.exp ((128*k^4+k^4)*T.val)) := by
  intro θ Z₀ p dp z
  let Z := fun r => Real.exp (-offset) • reversePhysicalWeightedCurvature W β r
  let E := fun r => ‖p r‖^2
  let J := fun r => d⁻¹^4*‖Z r‖^2+k^4*E r
  have hp : MemLp p 2 (timeMeasure T) :=
    ((reverse_physical_path_memLp W).continuousLinearMap_comp
      (cellExp β)).const_smul (Real.exp (-offset))
  have hz₀ : MemLp (Z₀ : ℝ → CellL2) 2 (timeMeasure T) :=
    reverse_physical_curvature_memLp W
  have hdp : MemLp dp 2 (timeMeasure T) :=
    ((time_volterra_memLp _ hz₀).continuousLinearMap_comp
      (cellExp β)).const_smul (Real.exp (-offset))
  have hz : MemLp z 2 (timeMeasure T) :=
    (hz₀.continuousLinearMap_comp (cellExp β)).const_smul (Real.exp (-offset))
  have hZ : MemLp Z 2 (timeMeasure T) :=
    ((Lp.memLp (reversePhysicalWeightedCurvature W β)).mono_measure
      Measure.restrict_le_self).const_smul (Real.exp (-offset))
  have iE : Integrable E (timeMeasure T) := hp.norm.integrable_sq
  have iZ := hZ.norm.integrable_sq
  have iJ : Integrable J (timeMeasure T) :=
    (iZ.const_mul (d⁻¹^4)).add (iE.const_mul (k^4))
  have iC : Integrable (fun r => d⁻¹^4*‖z r‖^2+d⁻¹^2*‖dp r‖^2+k^4*‖p r‖^2)
      (timeMeasure T) :=
    ((hz.norm.integrable_sq.const_mul (d⁻¹^4)).add
      (hdp.norm.integrable_sq.const_mul (d⁻¹^2))).add (iE.const_mul (k^4))
  have hkk : k^2≤k^4 := by nlinarith [sq_nonneg (k^2-1)]
  have hrow : ∀ᵐ r ∂timeMeasure T,
      d⁻¹^4*‖z r‖^2+d⁻¹^2*‖dp r‖^2+k^4*‖p r‖^2≤13*J r := by
    filter_upwards [chronological_reverse_jet W,
      reverse_physical_weighted_curvature_ae W β] with r hr hzr
    let a := Real.exp (-offset)
    have H := exp_return_derivatives_bound hr d β k hd hk hβ
    dsimp only at H
    rw [← hzr] at H
    have h₁ := mul_le_mul_of_nonneg_left H.1 (sq_nonneg a)
    have h₂ := mul_le_mul_of_nonneg_left H.2 (sq_nonneg a)
    have hp' : ‖p r‖^2=a^2*‖cellExp β (W.physicalPath (θ r))‖^2 := by
      dsimp only [p,a]; rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow]
    have hdp' : ‖dp r‖^2=a^2*‖cellExp β (cellVolterra (Z₀ r))‖^2 := by
      dsimp only [dp,a]; rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow]
    have hz' : ‖z r‖^2=a^2*‖cellExp β (Z₀ r)‖^2 := by
      dsimp only [z,a]; rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow]
    have hZ' : ‖Z r‖^2=a^2*‖reversePhysicalWeightedCurvature W β r‖^2 := by
      dsimp only [Z,a]; rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow]
    have HB₁ : d⁻¹^2*‖dp r‖^2≤d⁻¹^4*‖Z r‖^2+3*k^2*‖p r‖^2 := by
      rw [hdp',hZ',hp']; nlinarith only [h₁]
    have HB₂ : d⁻¹^4*‖z r‖^2≤9*d⁻¹^4*‖Z r‖^2+9*k^4*‖p r‖^2 := by
      rw [hz',hZ',hp']; nlinarith only [h₂]
    have hpower := mul_le_mul_of_nonneg_right hkk (sq_nonneg ‖p r‖)
    have hcurv : 0≤d⁻¹^4*‖Z r‖^2 := mul_nonneg (pow_nonneg (inv_nonneg.mpr hd.le) 4) (sq_nonneg _)
    dsimp only [J,E]
    nlinarith only [HB₁,HB₂,hpower,hcurv]
  have HI := integral_mono_ae iC (iJ.const_mul 13) hrow
  simp only [integral_const_mul] at HI
  have HG := reverse_normalized_physical_graph W hs hd β offset k hk hβ hU 0
    ⟨le_rfl,T.property⟩
  change E 0+(∫ r in (0:ℝ)..T.val,J r)≤_ at HG
  rw [intervalIntegral.integral_of_le T.property] at HG
  simp only [sub_zero] at HG
  have hE : 0≤E 0 := sq_nonneg _
  change (∫ r,(d⁻¹^4*‖z r‖^2+d⁻¹^2*‖dp r‖^2+k^4*‖p r‖^2) ∂timeMeasure T)≤_
  nlinarith only [HI,HG,hE]

end KS.Stability

