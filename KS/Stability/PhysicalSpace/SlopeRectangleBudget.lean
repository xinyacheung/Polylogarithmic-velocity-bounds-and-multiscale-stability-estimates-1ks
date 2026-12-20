import KS.Stability.PhysicalSpace.SlopeCleanSpatial
import KS.Stability.PhysicalSpace.SlopeRectangleMajorant
import KS.Stability.PhysicalSpace.SlopeUniformMass
import KS.Stability.PhysicalSpace.SlopePositiveTailBounds
import KS.Stability.Clamped.DaviesEnergyNorm

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- On one true positive band, the bulk is already the rough slope mass.
The error bound separates the inverse cutoff radius from the smoothing
radius, with the latter constant chosen before the mollifier or tolerance. -/
theorem slope_rectangle_budget (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (f : realL2Space) (a b : TimeInterval T)
    (ha : 0 < a.val) (hab : a.val ≤ b.val) (m o k : ℝ) (hm : |m|=1) (hk : 1 ≤ k)
    (hcap : ∀ t ∈ Icc ((s:ℝ)+a.val) ((s:ℝ)+b.val), ∀ x, |physicalKSHeightSlope φ hφ t x| ≤ k^3) :
    let z := slopeU φ hφ s T f
    let τ := projIcc 0 T.val T.property
    let w := daviesWeight m o
    let E := fun v : ℝ => ∫ x,w x*((z (τ v) x).re)^2
    ∃ L : ℝ, 0 ≤ L ∧ ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ δ > 0,
      ∀ (ρ : Schwartz) (ε : ℝ), 0 < ε → ε < δ → HasCompactSupport (ρ : ℝ → ℂ) →
        (∀ x, 0 ≤ (ρ x).re) → (∀ x, (ρ x).im=0) → (∫ x,(ρ x).re)=1 → (∀ x, ε < |x| → (ρ x).re=0) →
        ∃ A : ℝ, 0 ≤ A ∧ ∀ R : ℝ, 1 ≤ R →
          let χ := physicalLinearizedHeightCutoff R
          let Y := fun v => conservative_convolution (z (τ v)) ρ
          (∫ x in -(3*R)..3*R, (w x*(χ x)^2)*((Y b.val x)^2-(Y a.val x)^2)/2) ≤
          29*k^4*(∫ v in a.val..b.val, E v)+(b.val-a.val)*(A/R+L*(η+ε)) := by
  intro z τ w E
  obtain ⟨B,hB,H⟩ := slope_clean_spatial_budget k hk
  obtain ⟨K,hK⟩ := physicalKSHeightSlope_uniform_lipschitz φ hφ
    (add_pos_of_pos_of_nonneg (show (0:ℝ)<s from hs) a.property.1) (add_le_add_right hab (s:ℝ))
  obtain ⟨N,r,hN,hr,HN⟩ := slope_tail_smooth_bounds φ hφ s T (timeNNReal a) ha f
  let L₁ := 29*k^4*(2+‖z‖^2)
  let L₂ := (K:ℝ)^2*‖z‖^2+B*N
  have hL₁ : 0 ≤ L₁ := by dsimp [L₁]; positivity
  have hL₂ : 0 ≤ L₂ := by dsimp [L₂]; positivity
  have hreal := ((conservative_operator φ hφ s T).choose_spec f).1
  let W := weightMul (fun x => (Real.sqrt (w x) : ℂ)) (davies_sqrt_weight m o).1
  have hE : Continuous E := by
    have H (v : ℝ) : E v = ‖W (z (τ v))‖^2 := (davies_energy_norm m o _ (hreal (τ v))).symm
    rw [funext H]
    exact ((W.continuous.comp (z.continuous.comp continuous_projIcc)).norm).pow 2
  refine ⟨L₁+L₂,add_nonneg hL₁ hL₂,?_⟩
  intro η hη hη'
  obtain ⟨r',hr',HM⟩ := slope_uniform_mass_upper z η hη hη'
  refine ⟨min r r',lt_min hr hr',?_⟩
  intro ρ ε hε he hc hp hi hn hsupp
  obtain ⟨A,hA,HA⟩ := H ρ hc
  refine ⟨A*‖z‖^2,mul_nonneg hA (sq_nonneg _),?_⟩
  intro R hR χ Y
  let D := A*‖z‖^2/R+(L₁+L₂)*(η+ε)
  let M := fun v => 29*k^4*E v+D
  have hM : Continuous M := (continuous_const.mul hE).add continuous_const
  have hw := (davies_weight_caps m o).1.continuous
  have Hrect := slope_rectangle_majorant φ hφ s T hs f ρ hc (fun x => w x*(χ x)^2)
    (hw.mul ((physicalLinearizedHeightCutoff_smooth R).continuous.pow 2)) a b ha hab
    (show -(3*R) ≤ 3*R by linarith) M hM
  refine (Hrect ?_).trans_eq ?_
  · intro v hv
    let t : TimeInterval T := τ v
    have hvT : v ∈ Icc 0 T.val := ⟨a.property.1.trans hv.1,hv.2.trans b.property.2⟩
    have ht : t.val=v := congrArg Subtype.val (projIcc_of_mem (a := (0:ℝ)) (b := T.val) T.property hvT)
    let t' : Icc (timeNNReal a).val T.val := ⟨v,hv.1,hvT.2⟩
    have htime : includeTimeIntervalFrom (timeNNReal a) T t' = t := Subtype.ext ht.symm
    have hband : (s:ℝ)+t.val ∈ Icc ((s:ℝ)+a.val) ((s:ℝ)+b.val) := by
      rw [ht]; exact ⟨add_le_add_right hv.1 _,add_le_add_right hv.2 _⟩
    have Hs := HA φ hφ s T hs t (z t) m o R ε hm hR hε hp hi hn hsupp K (hcap _ hband) (hK _ hband)
    have Hm := HM ρ ε (lt_min_iff.mp he).2 hp hi hn hsupp t w hw.measurable
      (fun x => ⟨((davies_weight_caps m o).2 x).1.le,((davies_weight_caps m o).2 x).2.1⟩)
    have Hn := HN ρ ε (lt_min_iff.mp he).1 hc hp hi hn hsupp t'
    dsimp only at Hn
    rw [htime] at Hn
    have hnorm := pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm z t) 2
    have hm' := mul_le_mul_of_nonneg_left Hm (show 0 ≤ 29*k^4 by positivity)
    have hA' := mul_le_mul_of_nonneg_left hnorm (div_nonneg hA (zero_le_one.trans hR))
    have hN' := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hnorm (sq_nonneg (K:ℝ))) (mul_le_mul_of_nonneg_left Hn hB)) hε.le
    refine Hs.trans ?_
    change _ ≤ 29*k^4*E v+D
    change 29*k^4*(_) ≤ 29*k^4*(E v+η*(2+‖z‖^2)) at hm'
    dsimp only [D,L₁,L₂]
    have hcross := add_nonneg (mul_nonneg hL₁ hε.le) (mul_nonneg hL₂ hη.le)
    dsimp only [L₁,L₂] at hcross
    refine (add_le_add (add_le_add hm' hA') hN').trans ?_
    simp only [div_eq_mul_inv]
    linarith only [hcross]
  · change (∫ v in a.val..b.val, 29*k^4*E v+D) = _
    rw [intervalIntegral.integral_add (f := fun v => 29*k^4*E v) (g := fun _ => D) ((continuous_const.mul hE).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]

end KS.Stability
