import KS.Stability.FiniteIntervals.HLEntropyDivergenceZero
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
theorem finite_HL_actual_entropy_divergence (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L temp a b l h m V : ℝ} (hL : 0<L) (ab : a≤b) (lh : l≤h)
    (htime : ∀ t∈Icc a b,0<epoch+r^4*(L*t))
    (W Wt Wx : ℝ → ℝ → ℝ)
    (regs : ∀ g∈[W,Wt,Wx],ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc l h))
    (jets : ∀ t∈Icc a b,∀ z∈Icc l h,HasDerivAt (fun s => W s z) (Wt t z) t ∧ HasDerivAt (W t) (Wx t z) z)
    (bt : ∀ z∈Icc l h,W a z=0 ∧ W b z=0) (bx : ∀ t∈Icc a b,W t l=0 ∧ W t h=0) :
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let J := fun t => finiteProtectedHLEntropyStress (U t) ((L^3)⁻¹) (r^2/L) m
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))
    let FT := fun t z => deriv (fun s => W s z*((U s z-m)^2/2)) t
    let FX := fun t z => deriv (fun y => W t y*(finiteProtectedHLEntropyFlux (U t y) m-J t y)) z
    let DT := fun t z => deriv (fun s => W s z) t
    let DX := fun t z => deriv (W t) z
    (∫ z,temp*(FT z.1 z.2+FX z.1 z.2)-(temp*V/2)*(DT z.1 z.2+m*DX z.1 z.2) ∂μ)=0 := by
  intro U J μ FT FX DT DX
  let S := Icc a b ×ˢ Icc l h
  have H (k) (hk : k≤4) := finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=l) (h:=h) htime k hk
  have cU : ContinuousOn (Function.uncurry U) S := by
    have hh := H 0 (by decide)
    simp only [iteratedDeriv_zero] at hh
    exact hh.congr (by rintro ⟨s,z⟩ _; rfl)
  have c₁ : ContinuousOn (fun z : ℝ × ℝ => deriv (U z.1) z.2) S := by simpa only [iteratedDeriv_one] using H 1 (by decide)
  have c₂ : ContinuousOn (fun z : ℝ × ℝ => iteratedDeriv 2 (U z.1) z.2) S := H 2 (by decide)
  have c₃ : ContinuousOn (fun z : ℝ × ℝ => iteratedDeriv 3 (U z.1) z.2) S := H 3 (by decide)
  have c₄ : ContinuousOn (fun z : ℝ × ℝ => iteratedDeriv 4 (U z.1) z.2) S := H 4 (by decide)
  have cw := regs W (by simp)
  have ct := regs Wt (by simp)
  have cx := regs Wx (by simp)
  let v := fun z : ℝ × ℝ => U z.1 z.2-m
  have cv : ContinuousOn v S := cU.sub continuousOn_const
  let Uₜ := fun z : ℝ × ℝ => -(L^3)⁻¹*iteratedDeriv 4 (U z.1) z.2-(r^2/L)*iteratedDeriv 2 (U z.1) z.2-U z.1 z.2*deriv (U z.1) z.2
  have pde (z : ℝ × ℝ) (hz : z∈S) : HasDerivAt (fun s => U s z.2) (Uₜ z) z.1 :=
    hasDerivAt_finiteProtectedHLSlowVelocity_PDE φ hφ hL (htime z.1 hz.1) z.2
  have cP : ContinuousOn Uₜ S := ((continuousOn_const.mul c₄).sub (continuousOn_const.mul c₂)).sub (cU.mul c₁)
  have cJ : ContinuousOn (Function.uncurry J) S :=
    ((continuousOn_const.mul (cv.mul c₃)).add (continuousOn_const.mul (c₁.mul c₂))).sub (continuousOn_const.mul (cv.mul c₁))
  have cQ : ContinuousOn (fun z : ℝ × ℝ => finiteProtectedHLEntropyFlux (U z.1 z.2) m) S :=
    (continuousOn_const.mul ((cv.pow 2).div_const 2)).add ((cv.pow 3).div_const 3)
  have ftime : ContinuousOn (Function.uncurry FT) S := by
    apply ((ct.mul ((cv.pow 2).div_const 2)).add (cw.mul (cv.mul cP))).congr
    intro z hz
    have d := ((jets z.1 hz.1 z.2 hz.2).1.fun_mul ((((pde z hz).sub_const m).fun_pow 2).div_const 2)).deriv
    change deriv (fun s => W s z.2*((U s z.2-m)^2/2)) z.1=_
    rw [d]; dsimp only [v,Function.uncurry,Pi.add_apply,Pi.mul_apply,Pi.div_apply,Pi.pow_apply]
    norm_num; ring; simp
  have fspace : ContinuousOn (Function.uncurry FX) S := by
    apply ((((cw.mul ((continuousOn_const.mul (c₂.pow 2)).add (continuousOn_const.mul (c₁.pow 2)))).add
      (ct.mul ((cv.pow 2).div_const 2))).add (cx.mul (cQ.sub cJ))).sub ftime).congr
    intro z hz
    have d := physicalKS_finiteProtectedHL_weighted_slow_entropy_source φ hφ (p:=p) (x₀:=x₀) hL (htime z.1 hz.1) z.2 m W
      (jets z.1 hz.1 z.2 hz.2).1 (jets z.1 hz.1 z.2 hz.2).2
    exact eq_sub_of_add_eq' d
  have ux (t) (ht : t∈Icc a b) (z : ℝ) : DifferentiableAt ℝ (U t) z := by
    exact (finiteProtectedHLSlowVelocity_space_smooth φ hφ (htime t ht)).differentiable (by norm_num) z
  have jx (t) (ht : t∈Icc a b) (z : ℝ) : DifferentiableAt ℝ (J t) z := by
    have h := finiteProtectedHLSlowVelocity_space_smooth φ hφ (p:=p) (x₀:=x₀) (htime t ht)
    have h₀ : DifferentiableAt ℝ (U t) z := h.differentiable (by norm_num) z
    have h₁ : DifferentiableAt ℝ (deriv (U t)) z := by simpa only [iteratedDeriv_one] using h.differentiable_iteratedDeriv 1 (by decide) z
    have h₂ := h.differentiable_iteratedDeriv 2 (by decide) z
    have h₃ := h.differentiable_iteratedDeriv 3 (by decide) z
    change DifferentiableAt ℝ (fun x => -((L^3)⁻¹)*((U t x-m)*iteratedDeriv 3 (U t) x)+((L^3)⁻¹)*(deriv (U t) x*iteratedDeriv 2 (U t) x)-(r^2/L)*((U t x-m)*deriv (U t) x)) z
    fun_prop
  apply finite_HL_entropy_divergence_zero ab lh W U J
    (fun t ht z hz => (jets t ht z hz).1.differentiableAt) (fun t ht z hz => (jets t ht z hz).2.differentiableAt)
    (fun t ht z hz => (pde (t,z) ⟨ht,hz⟩).differentiableAt) (fun t ht z _ => ux t ht z) (fun t ht z _ => jx t ht z) bt bx
  · intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl
    · exact ftime
    · exact fspace
    · exact ct.congr fun z hz => (jets z.1 hz.1 z.2 hz.2).1.deriv
    · exact cx.congr fun z hz => (jets z.1 hz.1 z.2 hz.2).2.deriv
end KS.Stability



