import KS.Stability.PhysicalSpace.ActualFiniteTotalCurvature
import KS.Stability.DeepWings.DeepWindowRateAbsorption
import KS.Stability.FiniteIntervals.DeepGeometryIntegral

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators Topology

namespace KS.Stability

/-- On one true deep receiving slice, the fourth power of the joint
slope and its squared curvature spend one material reserve and a
fixed fraction of the current geometric reserve. The test is the
actual moving unmollified primitive. The other geometries stay in
the same estimate. -/
theorem physicalKS_finite_deep_joint_curvature_payment
    (Q a κ c σ : ℝ) (hQ₀ : 0 ≤ Q)
    (h₀ : 0 < 4/3-a-2*κ) (h₁ : a+2*κ < 4*c/3)
    (h₂ : 2*κ < a) (h₃ : a+2*κ+8*c < 27*σ) :
    ∃ m : ℝ, 1 < m ∧
      ∀ {n : ℕ} (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
        (s T : ℝ≥0) (P₀ : H1) (P : C(TimeInterval T,H1)),
        IsPhysicalLinearizedHeight φ hφ s T P₀ P →
        ∀ (t₀ : TimeInterval T) (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
          (i₀ : Fin n) (p s₀ l r V : ℝ) (χ : ℝ → ℝ),
        m ≤ V → l ≤ r → 0 < (s : ℝ)+(t₀ : ℝ) →
        let t := (s : ℝ)+(t₀ : ℝ)
        (∀ i, t ∈ Icc (j i).a (j i).b) →
        (∀ i x, x ∈ Icc l r →
          x+p*(t-s₀)-(j i).speed*(t-(j i).epoch) ∈
            Ioo ((j i).u+4*(j i).age*((j i).L : ℝ)) ((j i).v-4*(j i).age*((j i).L : ℝ))) →
        (∀ i, 0 ≤ (j i).θ) → (∀ i, 1 ≤ (j i).age) →
        ((j i₀).L : ℝ)=V → (j i₀).θ=V^(-2/3-a) →
        (∑ i,(j i).θ) ≤ 2*V^(-2/3-a) →
        (513 : ℝ)*2^2*(∑ i,(j i).θ*((j i).L : ℝ)^(2/3 : ℝ))^3 ≤ 2 →
        (∀ x ∈ Ioo l r, |deriv (physicalKSHeightSlope φ hφ t) (x+p*(t-s₀))| ≤ Q*V^(4/3 : ℝ)) →
        (∀ x ∈ Ioo l r, (j i₀).age*V^(2-κ)/2 ≤ (j i₀).bareObservation p s₀ t x) →
        let B := fun x => ∑ i,(j i).observe p s₀ x t
        let A := deriv B
        let D := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation p s₀ t) x)^2
        let G := fun x => ∑ i,(j i).θ/2*((j i).observedGeometry p s₀ t x)
        let G₀ := fun x => (j i₀).θ/2*((j i₀).observedGeometry p s₀ t x)
        let Y := fun x => Real.exp (-B x)*χ x*physicalLinearizedHeightGalileanValue s T P p s₀ (t,x)
        ∀ᵐ x : ℝ, x ∈ Ioo l r →
          (-(D x/4)-G x+(513*(A x)^4+34*(deriv A x)^2))*(Y x)^2 ≤
            (-(D x/8)-(G x-G₀ x)-V^(4/3-a-2*κ)/128)*(Y x)^2 := by
  let C := 34*(Q+1)^2
  obtain ⟨m,hm,hCut⟩ := deepColumn_window_residual_absorption C a κ c σ (by dsimp [C]; positivity) h₀ h₁ h₂ h₃
  refine ⟨m,hm,?_⟩
  intro n φ hφ s T P₀ P hP t₀ j i₀ p s₀ l r V χ hV hlr hpos
  dsimp only
  intro htI hBuf hθ hAges hL hθ₀ hTheta hLambda hQ hDeep
  let t := (s : ℝ)+(t₀ : ℝ)
  let B := fun x => ∑ i,(j i).observe p s₀ x t
  let A := deriv B
  let D := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation p s₀ t) x)^2
  let G := fun x => ∑ i,(j i).θ/2*((j i).observedGeometry p s₀ t x)
  let G₀ := fun x => (j i₀).θ/2*((j i₀).observedGeometry p s₀ t x)
  let Y := fun x => Real.exp (-B x)*χ x*physicalLinearizedHeightGalileanValue s T P p s₀ (t,x)
  let q := fun x => deriv (physicalKSHeightSlope φ hφ t) (x+p*(t-s₀))
  let Θ := ∑ i,(j i).θ
  let Λh := ∑ i,(j i).θ/(j i).age
  have hV₁ : 1 ≤ V := hm.le.trans hV
  have hVpos : 0 < V := zero_lt_one.trans_le hV₁
  have hΘ₀ : 0 ≤ Θ := Finset.sum_nonneg fun i _ => hθ i
  have hΛh : Λh ≤ Θ :=
    Finset.sum_le_sum fun i _ => div_le_self (hθ i) (hAges i)
  filter_upwards [physicalFiniteObservedLayers_total_curvature_ae j p s₀ t l r hpos hlr htI hBuf hθ]
    with x hx hxi
  have hxI : x ∈ Icc l r := ⟨hxi.1.le,hxi.2.le⟩
  have hA' : (deriv A x)^2 ≤ ((Θ*|q x|+Λh)/2)^2 := (hx hxi).2
  have hU₀ : Θ*|q x|+Λh ≤ 2*(Q+1)*V^(2/3-a) := by
    have H := hQ x hxi
    change |q x| ≤ Q*V^(4/3 : ℝ) at H
    have H₁ : 1 ≤ V^(4/3 : ℝ) := by
      simpa only [Real.rpow_zero] using
        (Real.rpow_le_rpow_of_exponent_le hV₁ (show (0:ℝ) ≤ 4/3 by norm_num))
    calc
      _ ≤ Θ*(|q x|+1) := by linarith only [hΛh]
      _ ≤ (2*V^(-2/3-a))*((Q+1)*V^(4/3 : ℝ)) :=
        mul_le_mul hTheta (by nlinarith only [H,H₁]) (by positivity) (by positivity)
      _ = _ := by
        calc
          _ = 2*(Q+1)*(V^(-2/3-a)*V^(4/3 : ℝ)) := by ring
          _ = _ := by rw [←Real.rpow_add hVpos,show (-2/3-a)+(4/3:ℝ)=2/3-a by ring]
  have hΛh₀ : 0 ≤ Λh := Finset.sum_nonneg fun i _ => div_nonneg (hθ i) (by linarith only [hAges i])
  have hU₁ : ((Θ*|q x|+Λh)/2)^2 ≤ ((Q+1)*V^(2/3-a))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hU₀]) 2
  have hPower : (V^(2/3-a))^2=V^(4/3-2*a) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hVpos.le]
    congr 1
    norm_num
    ring
  have hCurv : 34*(deriv A x)^2 ≤ C*V^(4/3-2*a) := by
    calc
      _ ≤ 34*((Q+1)*V^(2/3-a))^2 := mul_le_mul_of_nonneg_left (hA'.trans hU₁) (by norm_num)
      _ = _ := by rw [mul_pow,hPower]; dsimp [C]; ring
  let j₀ := j i₀
  let H := physicalKSGalileanHeight φ hφ j₀.speed j₀.epoch
  let z := (t,x+p*(t-s₀)-j₀.speed*(t-j₀.epoch))
  let h := j₀.age
  have hh : 0 < h := j₀.hAge
  have hpL : 0 < j₀.L := by exact_mod_cast hVpos.trans_eq hL.symm
  have hpX : 0 < h*V^(2-κ)/2 := by positivity
  have hDG := finiteClippedEnvelopeGeometry_of_deep_gap j₀.hab j₀.huv hh
    (show 0 < (j₀.L : ℝ) from hpL) hpX j₀.spaceLip (hDeep x hxi)
  have hLower : (h*V^(2-κ)/2)^2/(8*h^2*V^2) ≤ (j i₀).observedGeometry p s₀ t x := by
    change _ ≤ finiteClippedEnvelopeGeometry H j₀.hab j₀.huv j₀.age z
    have H := hDG.1
    rw [show (j₀.L : ℝ)=V from hL] at H
    exact H
  have hSum : V^(4/3-2*a) ≤ 1+V^(4/3-4*c/3)+V^(4/3-2*a)+V^(4/3-27*σ+8*c) := by
    linarith only [show 0 ≤ V^(4/3-4*c/3) by positivity,
      show 0 ≤ V^(4/3-27*σ+8*c) by positivity]
  have hC := hCut V (34*(deriv A x)^2) _ h hV hh hLower
    (hCurv.trans (mul_le_mul_of_nonneg_left hSum (by dsimp [C]; positivity)))
  have hG₀ : 34*(deriv A x)^2+V^(4/3-a-2*κ)/128 ≤ G₀ x := by
    change _ ≤ (j i₀).θ/2*((j i₀).observedGeometry p s₀ t x)
    rw [hθ₀]
    exact hC
  have hJ := hP.actual_finite_layers_joint_material_payment φ hφ s T P₀ P t₀ j p s₀ l r x χ
    hpos htI hBuf hxI hθ (C₄ := 513) (C₂ := 0) (k := 0) (by norm_num) (by norm_num)
    (by simpa only [mul_zero,zero_mul,add_zero] using hLambda)
  have hJ' : (-(D x/4)-G x+513*(A x)^4)*(Y x)^2 ≤ (-(D x/8)-G x)*(Y x)^2 := by
    simpa only [zero_mul,add_zero] using hJ
  change (-(D x/4)-G x+(513*(A x)^4+34*(deriv A x)^2))*(Y x)^2 ≤
    (-(D x/8)-(G x-G₀ x)-V^(4/3-a-2*κ)/128)*(Y x)^2
  nlinarith only [hJ',mul_le_mul_of_nonneg_right hG₀ (sq_nonneg (Y x))]


end KS.Stability
