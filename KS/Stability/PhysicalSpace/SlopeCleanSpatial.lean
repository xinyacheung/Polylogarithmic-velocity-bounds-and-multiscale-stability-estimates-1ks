import KS.Stability.PhysicalSpace.SlopeCutCommPair
import KS.Stability.PhysicalSpace.LinearizedHeightCutoffTraces
open Set MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- Eliminate both signed residuals on a finite receiving interval. The fixed
kernel cost is paid only when taking R to infinity. The commutator constant
is independent of R and of the smoothing radius. -/
theorem slope_clean_spatial_budget (k : ℝ) (hk : 1 ≤ k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ρ : Schwartz) (_ : HasCompactSupport (ρ : ℝ → ℂ)),
      ∃ A : ℝ, 0 ≤ A ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
        (s T : ℝ≥0) (_ : 0 < s) (t : TimeInterval T) (z : L2) (m o R ε : ℝ)
        (_ : |m|=1) (_ : 1 ≤ R) (_ : 0 < ε)
        (_ : ∀ r, 0 ≤ (ρ r).re) (_ : ∀ r, (ρ r).im=0) (_ : (∫ r,(ρ r).re)=1)
        (_ : ∀ r, ε < |r| → (ρ r).re=0) (K : ℝ≥0),
        let U := physicalKSHeightSlope φ hφ ((s : ℝ)+t.val)
        let V := conservative_convolution z ρ
        let F := conservative_convolution (fun y => (U y : ℂ)*z y) ρ
        let w := daviesWeight m o
        let χ := physicalLinearizedHeightCutoff R
        let G := fun x => -iteratedDeriv 4 V x-iteratedDeriv 2 V x-deriv F x
        (∀ x, |U x| ≤ k^3) → LipschitzWith K U →
        (∫ x in -(3*R)..3*R, w x*(χ x)^2*(V x*G x)) ≤
          29*k^4*(∫ x, w x*(V x)^2) + A/R*‖z‖^2 +
            ε*((K:ℝ)^2*‖z‖^2+B*((∫ x,(V x)^2)+(∫ x,(deriv V x)^2))) := by
  obtain ⟨B,hB,HC⟩ := slope_cut_commutator_pair
  refine ⟨B,hB,?_⟩
  intro ρ hc
  obtain ⟨A,hA,HE⟩ := slope_outer_slice_on ρ hc (k^3)
  refine ⟨A,hA,?_⟩
  intro φ hφ s T hs t z m o R ε hm hR hε hp hi hn hsup K U V F w χ G hu hK
  let l := -(3*R); let r := 3*R
  let Ω := Ioc l r
  have hpos : 0 < R := zero_lt_one.trans_le hR
  have hlr : l ≤ r := by dsimp [l,r]; linarith
  have hbd (x : ℝ) (hx : 2*R < |x|) := (physicalLinearizedHeightCutoff_geometry hpos x).2.2.2 hx
  have hL := hbd l (by dsimp [l]; rw [abs_neg,abs_of_pos (by positivity)]; linarith)
  have hR' := hbd r (by dsimp [r]; rw [abs_of_pos (by positivity)]; linarith)
  have hχ := physicalLinearizedHeightCutoff_smooth R
  let Y := χ*V
  let J := fun x => deriv w x*Y x+w x*deriv Y x
  let C := centeredLinearizedHeightDriftError ρ U (fun x => (z x).re)
  let E := fun x => w x*Y x*linearizedHeightCutoffSource χ V 0 x+w x*Y x*deriv χ x*F x
  let Q := fun x => C x*(χ x*J x)
  have H := actual_cut_slope φ hφ s T hs t z ρ hc hi χ hχ m o k hm hk hlr
    (hL 0) (hR' 0) (by simpa only [iteratedDeriv_one] using hL 1)
    (by simpa only [iteratedDeriv_one] using hR' 1) (fun x _ => hu x)
  have hw := (davies_weight_caps m o).1
  have hw₀ (x : ℝ) := ((davies_weight_caps m o).2 x).1
  have hw₁ (x : ℝ) : |w x| ≤ 1 := (abs_of_pos (hw₀ x)).trans_le ((davies_weight_caps m o).2 x).2.1
  have hV := smooth_real_convolution 4 z ((Lp.memLp z).locallyIntegrable (by norm_num)) ρ hc
  have hν := (Lp.memLp z).of_le_mul (g := (z : ℝ → ℂ)) (f := fun y => (U y : ℂ)*z y)
    ((Complex.continuous_ofReal.comp hK.continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable z))
    (.of_forall fun x => by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hu x) (norm_nonneg _))
  have hF : ContDiff ℝ 1 F := smooth_real_convolution 1 _ (hν.locallyIntegrable (by norm_num)) ρ hc
  have hCV : Continuous V := hV.continuous
  have hCY : ContDiff ℝ 4 Y := hχ.mul hV
  have hCS : Continuous (linearizedHeightCutoffSource χ V 0) := by
    unfold linearizedHeightCutoffSource
    fun_prop (disch := decide)
  have hCE : Continuous E := (((hw.continuous.mul hCY.continuous).mul hCS).add
    (((hw.continuous.mul hCY.continuous).mul (hχ.continuous_deriv (by decide))).mul hF.continuous))
  have hC : Continuous C := by
    have hh : C = fun x => -(F x-U x*V x) := funext fun x => by
      have hh := slope_flux_error φ hφ s T hs t z ρ hi x
      change F x-U x*V x = -C x at hh
      linarith
    rw [hh]; exact (hF.continuous.sub (hK.continuous.mul hCV)).neg
  have hCJ : Continuous J := ((hw.continuous_deriv (by decide)).mul hCY.continuous).add
    (hw.continuous.mul (hCY.continuous_deriv (by decide)))
  have hCQ : Continuous Q := hC.mul (hχ.continuous.mul hCJ)
  have hIV (n : ℕ) := (slope_fixed_kernel_sq ρ hc n).choose_spec.2 z
  have he := HE R hR U w hK.continuous hu hw₁ z Ω
  have hq := HC R m o V U K z ρ ε Ω hR hm (hV.differentiable (by decide)) (hIV 0).1
    (by simpa only [iteratedDeriv_one] using (hIV 1).1) hK hε hp hn hsup
  have hErr : (∫ x in l..r,E x-Q x) ≤ A/R*‖z‖^2+ε*((K:ℝ)^2*‖z‖^2+B*((∫ x,(V x)^2)+(∫ x,(deriv V x)^2))) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hlr ((hCE.sub hCQ).intervalIntegrable _ _)
      ((hCE.abs.add hCQ.abs).intervalIntegrable _ _) (fun x _ => (le_abs_self _).trans (abs_sub _ _))
    change (∫ x in l..r,E x-Q x) ≤ ∫ x in l..r,|E x|+|Q x| at h
    rw [intervalIntegral.integral_add (hCE.abs.intervalIntegrable _ _) (hCQ.abs.intervalIntegrable _ _)] at h
    simpa only [intervalIntegral.integral_of_le hlr] using h.trans (add_le_add
      (show (∫ x in l..r, |E x|) ≤ _ by rw [intervalIntegral.integral_of_le hlr]; exact he)
      (show (∫ x in l..r, |Q x|) ≤ _ by rw [intervalIntegral.integral_of_le hlr]; exact hq))
  have hD : 0 ≤ ∫ x in l..r,w x*(iteratedDeriv 2 Y x)^2 := intervalIntegral.integral_nonneg hlr
    (fun x _ => mul_nonneg (hw₀ x).le (sq_nonneg _))
  have hEM : (∫ x in l..r, w x*(Y x)^2) ≤ ∫ x, w x*(V x)^2 := by
    have hI : Integrable (fun x => w x*(V x)^2) volume := ((hIV 0).1).mono'
      (hw.continuous.mul (hCV.pow 2)).aestronglyMeasurable (.of_forall fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (hw₀ x).le (sq_nonneg _))]
        simpa using mul_le_mul_of_nonneg_right ((davies_weight_caps m o).2 x).2.1 (sq_nonneg (V x)))
    rw [intervalIntegral.integral_of_le hlr]
    refine (integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (hw₀ x).le (sq_nonneg _)) hI.integrableOn
      (.of_forall fun x => mul_le_mul_of_nonneg_left ?_ (hw₀ x).le)).trans
      (setIntegral_le_integral hI (.of_forall fun x => mul_nonneg (hw₀ x).le (sq_nonneg _)))
    change (χ x*V x)^2 ≤ _
    rw [mul_pow]
    have hx := physicalLinearizedHeightCutoff_geometry hpos x
    simpa using mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2.1 2) (sq_nonneg (V x))
  have hEq (x : ℝ) : w x*Y x*linearizedHeightCutoffSource χ V 0 x + χ x*(-C x)*J x +
      w x*Y x*deriv χ x*F x = E x-Q x := by dsimp [E,Q]; ring
  change (∫ x in l..r,w x*Y x*(χ x*G x))+_/4 ≤ 29*k^4*(∫ x in l..r,w x*(Y x)^2)+(∫ x in l..r, w x*Y x*linearizedHeightCutoffSource χ V 0 x + χ x*(-C x)*J x + w x*Y x*deriv χ x*F x) at H
  simp_rw [hEq] at H
  have hg (x : ℝ) : w x*(χ x)^2*(V x*G x) = w x*Y x*(χ x*G x) := by change _ = w x*(χ x*V x)*_; ring
  simp_rw [hg]
  change (∫ x in l..r,_) ≤ _
  linarith only [H,hD,hErr,mul_le_mul_of_nonneg_left hEM (show 0 ≤ 29*k^4 by positivity)]

end KS.Stability
