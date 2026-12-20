import KS.Stability.Localization.FourthToSquare
open MeasureTheory Filter
open scoped Topology
namespace KS.Stability
/-- The spatial and temporal Gibbs-test jets have their natural strong
moments when measured on the very same receiver as the velocity. -/
theorem local_smoothed_jet_convergence {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (u X m T : ℕ→Z→ℝ) (w : Z→ℝ) (e : ℕ→ℝ)
    (xm : ∀ n,Integrable (fun z => (X n z-u n z)^4) μ)
    (um : ∀ n,Integrable (fun z => (u n z-w z)^4) μ)
    (fm : ∀ n,Integrable (fun z => (m n z-(u n z)^2)^2) μ)
    (wm : ∀ n,Integrable (fun z => ((u n z)^2-(w z)^2)^2) μ)
    (xi : ∀ n,Integrable (fun z => (X n z-w z)^4) μ)
    (ti : ∀ n,Integrable (fun z => (T n z+(w z)^2/2)^2) μ)
    (err : ∀ n,∀ᵐ z ∂μ,|T n z+m n z/2|≤e n)
    (ex : Tendsto (fun n => ∫ z,(X n z-u n z)^4 ∂μ) atTop (𝓝 0))
    (eu : Tendsto (fun n => ∫ z,(u n z-w z)^4 ∂μ) atTop (𝓝 0))
    (ef : Tendsto (fun n => ∫ z,(m n z-(u n z)^2)^2 ∂μ) atTop (𝓝 0))
    (ew : Tendsto (fun n => ∫ z,((u n z)^2-(w z)^2)^2 ∂μ) atTop (𝓝 0))
    (et : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z,(X n z-w z)^4 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ z,(T n z+(w z)^2/2)^2 ∂μ) atTop (𝓝 0) := by
  constructor
  · have price (n : ℕ) := integral_mono (xi n) (((xm n).add (um n)).const_mul 8) (fun z => by
      change (X n z-w z)^4 ≤ 8*((X n z-u n z)^4+(u n z-w z)^4)
      let a := X n z-u n z
      let b := u n z-w z
      rw [show X n z-w z=a+b by dsimp [a,b]; ring]
      change (a+b)^4≤8*(a^4+b^4)
      nlinarith only [sq_nonneg ((a-b)*(a+b)),sq_nonneg ((a-b)^2)])
    simp only [integral_const_mul] at price
    apply squeeze_zero (fun n => integral_nonneg fun z => by positivity) price
    have H := (ex.add eu).const_mul 8
    simp only [add_zero,mul_zero] at H
    exact H.congr' (Eventually.of_forall fun n => by rw [←integral_add (xm n) (um n)]; rfl)
  · let V := μ.real Set.univ
    have price (n : ℕ) := integral_mono_ae (ti n)
      ((((integrable_const ((e n)^2) (μ:=μ)).add (fm n)).add (wm n)).const_mul 3) ((err n).mono fun z h => by
        change (T n z+(w z)^2/2)^2 ≤ 3*((e n)^2+(m n z-(u n z)^2)^2+((u n z)^2-(w z)^2)^2)
        let a := T n z+m n z/2
        let b := m n z-(u n z)^2
        let c := (u n z)^2-(w z)^2
        have ha : a^2 ≤ (e n)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
        rw [show T n z+(w z)^2/2=a-b/2-c/2 by dsimp [a,b,c]; ring]
        change (a-b/2-c/2)^2≤3*((e n)^2+b^2+c^2)
        nlinarith only [ha,sq_nonneg (a+b/2),sq_nonneg (a+c/2),sq_nonneg (b-c),sq_nonneg b,sq_nonneg c])
    simp only [integral_const_mul] at price
    apply squeeze_zero (fun n => integral_nonneg fun z => by positivity) price
    have H := ((((et.pow 2).const_mul V).add ef).add ew).const_mul 3
    simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero] at H
    apply H.congr' (Eventually.of_forall fun n => ?_)
    change 3 * (μ.real Set.univ * e n ^ 2 + _ + _) = _
    rw [←show (∫ _ : Z,(e n)^2 ∂μ)=μ.real Set.univ*(e n)^2 by simp [smul_eq_mul],
      ←integral_add (integrable_const ((e n)^2) (μ:=μ)) (fm n)]
    exact congrArg (fun y : ℝ => 3*y) (integral_add ((integrable_const ((e n)^2) (μ:=μ)).add (fm n)) (wm n)).symm

end KS.Stability
