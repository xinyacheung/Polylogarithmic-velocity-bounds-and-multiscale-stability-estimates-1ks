import KS.Stability.Reverse.ProtectedDeepCoefficient
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators
namespace KS.Stability
/-- Uniform joint-ancestor curvature on the entire protected slice.
No depth of the latest gap is needed by the wall comparison. -/
theorem joint_wall_protected_curvature {n : ℕ} (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (a V Q t p s₀ l r : ℝ)
    (_hQ₀ : 0≤Q) (hV : 1≤V) (hlr : l≤r) (hpos : 0<t)
    (htI : ∀ i,t∈Icc (j i).a (j i).b)
    (hBuf : ∀ i x,x∈Icc l r → x+p*(t-s₀)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)))
    (hθ : ∀ i,0≤(j i).θ) (hAges : ∀ i,1≤(j i).age)
    (hTheta : (∑ i,(j i).θ)≤2*V^(-2/3-a))
    (hQ : ∀ x∈Ioo l r,|deriv (physicalKSHeightSlope φ hφ t) (x+p*(t-s₀))|≤Q*V^(4/3:ℝ)) :
    let A := deriv (fun x => ∑ i,(j i).observe p s₀ x t)
    ∀ᵐ x ∂volume,x∈Ioo l r → 34*(deriv A x)^2≤34*(Q+1)^2*V^(4/3-2*a) := by
  dsimp only
  let C := 34*(Q+1)^2
  let B := fun x => ∑ i,(j i).observe p s₀ x t
  let A := deriv B



  let q := fun x => deriv (physicalKSHeightSlope φ hφ t) (x+p*(t-s₀))
  let Θ := ∑ i,(j i).θ
  let Λh := ∑ i,(j i).θ/(j i).age
  have hV₁ : 1 ≤ V := hV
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
  exact hCurv
end KS.Stability
