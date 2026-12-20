import KS.Stability.PhysicalSpace.NaturalStripRepresentatives
import KS.Energy.H2GlobalBound
open Set Real
open scoped NNReal
namespace KS.Stability
/-- Uniform over the initial slope L² ball on each fixed positive
strip. In particular T=4 supplies the early cap before the long clock. -/
theorem polylog_physical_strip_cap (R T : ℝ≥0) (hT : 1≤T) :
    ∃ E : ℝ,0≤E ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ),‖h1D1 φ‖≤(R:ℝ) →
      ∀ s∈Icc (1:ℝ) T,∀ x, |physicalKSHeightSlope φ hφ s x|≤E := by
  let A := Real.exp ((T:ℝ)/4)*(R:ℝ)
  let L := (Real.exp (1/4)+2*Real.exp (1/2))*(R:ℝ)
  let B := Real.exp ((T:ℝ)/4)*L+h2EndpointTimeBound 0 T*(A*A)
  let Z := max 1 h2RepresentativeConstant0
  have zp : 0≤Z := zero_le_one.trans (le_max_left ..)
  refine ⟨max 0 (2*(Z*B)),le_max_left ..,?_⟩
  intro φ hφ rad s hs x
  let Φ := globalHeightRestriction T (globalHeight φ hφ)
  let u := heightSlopeTrajectory T Φ
  let f := h1D1 φ
  let t : Icc ((1:ℝ≥0):ℝ) T := ⟨s,hs⟩
  let U := mildH2TrajectoryFrom 0 1 T zero_lt_one f u
  obtain ⟨_,_,_,jets⟩ := physicalKS_natural_strip_representatives φ hφ 1 T zero_lt_one hT
  have eq := (jets t x).1
  have bound : ‖u‖≤A := by
    apply (ContinuousMap.norm_le _ (by dsimp only [A];positivity)).mpr
    intro w
    have H := norm_h1D1_globalHeight_le_exp_of_le φ hφ T (timeNNReal w) w.2.2
    exact H.trans (by dsimp only [A]; rw [show (1/4:ℝ)*(T:ℝ)=(T:ℝ)/4 by ring];exact mul_le_mul_of_nonneg_left rad (Real.exp_pos _).le)
  have lin := h2N2_evolutionL2ToH2_le 0 1 zero_lt_one f
  have lin' : h2N2 (evolutionL2ToH2 0 1 zero_lt_one f)≤L := by
    norm_num only [NNReal.coe_one,sub_zero,mul_one,Real.one_rpow] at lin
    exact lin.trans (mul_le_mul_of_nonneg_left rad (by positivity))
  let lag : ℝ≥0 := ⟨s-1,sub_nonneg.mpr hs.1⟩
  have linear := h2N2_evolutionH2_le 0 lag (evolutionL2ToH2 0 1 zero_lt_one f)
  have l2 : h2N2 (linearH2TrajectoryFrom 0 1 T zero_lt_one f t)≤Real.exp ((T:ℝ)/4)*L := by
    apply linear.trans
    exact mul_le_mul (Real.exp_le_exp.mpr (by change (1/4-0)*(s-1)≤_;linarith only [hs.2])) lin'
      (h2N2_nonneg _) (Real.exp_pos _).le
  have du := h2N2_duhamelH2_le_on 0 T u u (includeTimeIntervalFrom 1 T t)
  have d2 := du.trans (mul_le_mul_of_nonneg_left (mul_self_le_mul_self (norm_nonneg u) bound) (h2EndpointTimeBound_nonneg 0 T))
  have total : h2N2 (U t)≤B := by
    change ‖h2Jphys (_-_)‖≤_
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add l2 d2)
  have price := ((Complex.abs_re_le_norm _).trans ((h2Representative0 (U t)).norm_coe_le_norm x)).trans (norm_h2Representative0_le _)
  have ans := price.trans (mul_le_mul (le_max_right ..) ((norm_le_h2N2 _).trans total) (norm_nonneg _) zp)
  apply le_trans _ (le_max_right ..)
  change |2*(_ : ℂ).re|≤2*(Z*B)
  rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left ans (by norm_num)
end KS.Stability