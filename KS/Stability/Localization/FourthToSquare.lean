import KS.Stability.Localization.SquareSmoothingFourthBudget
open Set MeasureTheory Filter
open scoped Topology
namespace KS.Stability
/-- Strong fourth convergence implies strong square convergence of the
quadratic flux; the common fourth bound is supplied by the limit and
the converging error alone. -/
theorem local_fourth_to_square {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (u : ℕ → Z → ℝ) (w : Z → ℝ) (wm : AEStronglyMeasurable w μ)
    (um : ∀ n,AEStronglyMeasurable (u n) μ) (wi : Integrable (fun z => (w z)^4) μ)
    (di : ∀ n,Integrable (fun z => (u n z-w z)^4) μ)
    (err : Tendsto (fun n => ∫ z,(u n z-w z)^4 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z,((u n z)^2-(w z)^2)^2 ∂μ) atTop (𝓝 0) := by
  let D := fun n z => (u n z-w z)^2
  let S := fun n z => (w z+u n z)^2
  let R := fun n z => ((u n z)^2-(w z)^2)^2
  let I := fun n => ∫ z,(u n z-w z)^4 ∂μ
  let A := ∫ z,(w z)^4 ∂μ
  have inv (n : ℕ) (z : Z) : (w z-u n z)^4=(u n z-w z)^4 := by ring
  have dom (n : ℕ) (z : Z) : (w z+u n z)^4≤128*(w z)^4+8*(u n z-w z)^4 := by
    let x := w z
    let y := u n z-w z
    have q : (2*x+y)^2≤2*((2*x)^2+y^2) := by nlinarith only [sq_nonneg (2*x-y)]
    have r := pow_le_pow_left₀ (sq_nonneg _) q 2
    have b : (2*x+y)^4≤128*x^4+8*y^4 := by nlinarith only [r,sq_nonneg ((2*x)^2-y^2)]
    convert b using 1; dsimp only [x,y]; ring
  have si (n : ℕ) : Integrable (fun z => (w z+u n z)^4) μ := by
    apply ((wi.const_mul 128).add ((di n).const_mul 8)).mono' ((wm.add (um n)).pow 4)
    exact Eventually.of_forall fun z => by
      change |(w z+u n z)^4|≤_
      rw [abs_of_nonneg (by positivity)]
      exact dom n z
  have bd (n : ℕ) : (∫ z,R n z ∂μ)≤Real.sqrt (I n)*Real.sqrt (128*A+8*I n) := by
    have dm : MemLp (D n) 2 μ := (memLp_two_iff_integrable_sq (((um n).sub wm).pow 2)).mpr (by simpa only [D,Pi.pow_apply,Pi.sub_apply,←pow_mul,show (2:ℕ)*2=4 by decide] using di n)
    have sm : MemLp (S n) 2 μ := (memLp_two_iff_integrable_sq ((wm.add (um n)).pow 2)).mpr (by simpa only [S,Pi.pow_apply,Pi.add_apply,←pow_mul,show (2:ℕ)*2=4 by decide] using si n)
    have ri : Integrable (R n) μ := (memLp_one_iff_integrable.mp (dm.fun_mul (r:=1) sm)).congr
      (Eventually.of_forall fun z => by dsimp [D,S,R]; ring)
    have P := shell_time_cauchy μ (R n) (D n) (S n) 1 zero_le_one ri dm sm
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun z => by dsimp only [R,D,S]; rw [abs_of_nonneg (sq_nonneg _)]; exact le_of_eq (by ring))
    have sum := local_square_smoothing_fourth_budget μ w (u n) (I n) A wi
      (by simpa only [inv n] using di n) (si n) (by simp only [inv n,I,le_refl]) le_rfl
    have C := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt sum) (Real.sqrt_nonneg (I n))
    apply (le_abs_self _).trans
    apply le_trans P
    simpa only [D,S,I,one_mul,←pow_mul,show (2:ℕ)*2=4 by decide] using C
  have zero := err.sqrt.mul ((tendsto_const_nhds (x:=128*A)).add (err.const_mul 8)).sqrt
  simp only [Real.sqrt_zero,zero_mul] at zero
  exact squeeze_zero (fun n => integral_nonneg (fun _ => sq_nonneg _)) bd zero
end KS.Stability
