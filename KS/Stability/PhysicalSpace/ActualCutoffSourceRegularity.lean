import KS.Stability.PhysicalSpace.ActualNormalizedCutoffSources
import KS.Stability.Estimates.FixedCompactFourierData

open Set Filter MeasureTheory
open scoped FourierTransform ContDiff Topology

namespace KS.Stability

/-- Each conservative source slot has exactly the available spatial
regularity. Four derivatives of the cutoff suffice to retain all
needed integrability on the finite interval. -/
theorem realLocalCutoffSource_contDiff (ε : ℝ) (χ v : ℝ → ℝ)
    (hχ : ContDiff ℝ 4 χ) (hv : ContDiff ℝ 4 v) (j : Fin 4) :
    ContDiff ℝ (j.val : ℕ∞ω) (realLocalCutoffSource ε χ v j) := by
  have hc1 : ContDiff ℝ 3 (deriv χ) := hχ.deriv'
  have hc2 : ContDiff ℝ 2 (iteratedDeriv 2 χ) := by
    rw [show (2 : ℕ) = 1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
    exact hc1.deriv'
  have hc3 : ContDiff ℝ 1 (iteratedDeriv 3 χ) := by
    rw [show (3 : ℕ) = 2+1 by decide,iteratedDeriv_succ]
    exact hc2.deriv'
  have hc4 : Continuous (iteratedDeriv 4 χ) := hχ.continuous_iteratedDeriv 4 le_rfl
  fin_cases j
  · change ContDiff ℝ 0 _
    rw [contDiff_zero]
    change Continuous (fun x => -iteratedDeriv 4 χ x*v x -
        ε*iteratedDeriv 2 χ x*v x+deriv χ x*(v x)^2/2)
    fun_prop
  · change ContDiff ℝ 1 (fun x => 4*iteratedDeriv 3 χ x*v x+
        2*ε*deriv χ x*v x-χ x*(v x)^2/2)
    have hV : ContDiff ℝ 1 v := hv.of_le (by norm_num)
    have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
    have hχd : ContDiff ℝ 1 (deriv χ) := hc1.of_le (by norm_num)
    fun_prop
  · change ContDiff ℝ 2 (fun x => -6*iteratedDeriv 2 χ x*v x)
    have hV : ContDiff ℝ 2 v := hv.of_le (by norm_num)
    fun_prop
  · change ContDiff ℝ 3 (fun x => 4*deriv χ x*v x)
    have hV : ContDiff ℝ 3 v := hv.of_le (by norm_num)
    fun_prop

theorem realLocalCutoffSource_eq_zero_outside (ε : ℝ) (χ v : ℝ → ℝ)
    {l u : ℝ} (hχ : ∀ x ∉ Icc l u, χ x = 0)
    (j : Fin 4) (x : ℝ) (hx : x ∉ Icc l u) :
    realLocalCutoffSource ε χ v j x = 0 := by
  have hNear : ∀ᶠ y in 𝓝 x, y ∈ (Icc l u)ᶜ := isClosed_Icc.isOpen_compl.mem_nhds hx
  have he : χ =ᶠ[𝓝 x] fun _ : ℝ => 0 := hNear.mono fun y hy => hχ y hy
  have hD (n : ℕ) : iteratedDeriv n χ x = 0 := by
    rw [he.iteratedDeriv_eq,iteratedDeriv_fun_const_zero]
  have h1 : deriv χ x = 0 := by simpa only [iteratedDeriv_one] using hD 1
  fin_cases j <;> norm_num [realLocalCutoffSource,hχ x hx,hD,h1]

theorem realLocalCutoffSource_joint_continuousOn (ε : ℝ) (χ : ℝ → ℝ)
    (hχ : ContDiff ℝ 4 χ) {f : ℝ → ℝ → ℝ} {a b : ℝ}
    (hF : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ (univ : Set ℝ))) (j : Fin 4) :
    ContinuousOn (fun z : ℝ × ℝ => realLocalCutoffSource ε χ (f z.1) j z.2)
      (Icc a b ×ˢ (univ : Set ℝ)) := by
  let S := Icc a b ×ˢ (univ : Set ℝ)
  have hc (n : ℕ) (hn : n ≤ 4) :
      ContinuousOn (fun z : ℝ × ℝ => iteratedDeriv n χ z.2) S :=
    ((hχ.continuous_iteratedDeriv n (by exact_mod_cast hn)).comp continuous_snd).continuousOn
  have c₀ : ContinuousOn (fun z : ℝ × ℝ => χ z.2) S := by simpa only [iteratedDeriv_zero] using hc 0 (by decide)
  have c₁ : ContinuousOn (fun z : ℝ × ℝ => deriv χ z.2) S := by simpa only [iteratedDeriv_one] using hc 1 (by decide)
  have c₂ := hc 2 (by decide)
  have c₃ := hc 3 (by decide)
  have c₄ := hc 4 (by decide)
  have h : ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2) S := hF
  fin_cases j
  · change ContinuousOn (fun z : ℝ × ℝ => -iteratedDeriv 4 χ z.2*f z.1 z.2-
      ε*iteratedDeriv 2 χ z.2*f z.1 z.2+deriv χ z.2*(f z.1 z.2)^2/2) S
    exact (((c₄.neg.mul h).sub ((continuousOn_const.mul c₂).mul h)).add
      ((c₁.mul (h.pow 2)).div_const _))
  · change ContinuousOn (fun z : ℝ × ℝ => 4*iteratedDeriv 3 χ z.2*f z.1 z.2+
      2*ε*deriv χ z.2*f z.1 z.2-χ z.2*(f z.1 z.2)^2/2) S
    exact ((((continuousOn_const.mul c₃).mul h).add
      ((continuousOn_const.mul c₁).mul h)).sub ((c₀.mul (h.pow 2)).div_const _))
  · change ContinuousOn (fun z : ℝ × ℝ => -6*iteratedDeriv 2 χ z.2*f z.1 z.2) S
    exact (continuousOn_const.mul c₂).mul h
  · change ContinuousOn (fun z : ℝ × ℝ => 4*deriv χ z.2*f z.1 z.2) S
    exact (continuousOn_const.mul c₁).mul h


end KS.Stability
