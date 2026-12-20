import KS.Stability.FiniteIntervals.HLActualCapCut
open Set Filter
open scoped Topology ContDiff
namespace KS.Stability
/-- Fixed first-jet interpolation cutoff. Both outer traces vanish;
its second derivative bound scales exactly as the inverse width squared. -/
theorem local_first_jet_cutoff :
    ∃ C : ℝ, 0≤C ∧ ∀ (c B : ℝ),0<B →
    let w := fun x => hLUnitBump ((x-c)/B)
    ContDiff ℝ 2 w ∧ (∀ x,0≤w x) ∧ (∀ x∈Icc (c-B) (c+B),w x=1) ∧
    (∀ x∈Icc (c-3*B) (c+3*B),|w x|≤1 ∧ |deriv (deriv w) x|≤C/B^2) ∧
    w (c-3*B)=0 ∧ w (c+3*B)=0 ∧ deriv w (c-3*B)=0 ∧ deriv w (c+3*B)=0 := by
  let β := hLUnitBump
  let d := deriv (β : ℝ → ℝ)
  let dd := deriv d
  have sm : ContDiff ℝ 2 (β : ℝ → ℝ) := β.contDiff
  have d₁ : ContDiff ℝ 1 d := sm.deriv'
  have dc : Continuous dd := d₁.continuous_deriv (by norm_num)
  obtain ⟨C,bd⟩ := (isCompact_Icc (a:=(-3:ℝ)) (b:=3)).exists_bound_of_continuousOn dc.continuousOn
  refine ⟨max C 0,le_max_right ..,?_⟩
  intro c B bp w
  have aff (x) : HasDerivAt (fun z : ℝ => (z-c)/B) (1/B) x := ((hasDerivAt_id x).sub_const c).div_const B
  have wj (x : ℝ) : HasDerivAt w (d ((x-c)/B)/B) x := by
    simpa only [Function.comp_def,mul_one_div,w,d,β] using ((sm.differentiable (by norm_num) _).hasDerivAt.comp x (aff x))
  have dj (x : ℝ) : HasDerivAt d (dd x) x := (d₁.differentiable (by norm_num) x).hasDerivAt
  have D : deriv w=fun x => d ((x-c)/B)/B := funext fun x => (wj x).deriv
  have D₂ (x : ℝ) : deriv (deriv w) x=dd ((x-c)/B)/B^2 := by
    rw [D]
    have H := (((dj _).comp x (aff x)).div_const B).deriv
    simp only [Function.comp_def,mul_one_div] at H
    exact H.trans (by ring)
  have smooth : ContDiff ℝ 2 w := sm.comp (by fun_prop : ContDiff ℝ 2 (fun z : ℝ => (z-c)/B))
  have outside x (hx : 2 < |(x-c)/B|) : w=ᶠ[𝓝 x] (fun _ => 0) := by
    have ct : Continuous (fun z : ℝ => |(z-c)/B|) := by fun_prop
    filter_upwards [(isOpen_lt continuous_const ct).mem_nhds hx] with z hz
    exact β.zero_of_le_dist (by change 2≤dist ((z-c)/B) 0; simpa only [Real.dist_eq,sub_zero] using hz.le)
  have l := outside (c-3*B) (by rw [show (c-3*B-c)/B= -3 by field_simp [bp.ne']; ring]; norm_num)
  have r := outside (c+3*B) (by rw [show (c+3*B-c)/B=3 by field_simp [bp.ne']; ring]; norm_num)
  refine ⟨smooth,fun _ => β.nonneg,?_,?_,l.eq_of_nhds,r.eq_of_nhds,?_,?_⟩
  · intro x hx
    apply β.one_of_mem_closedBall
    change dist ((x-c)/B) 0≤1; rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos bp,div_le_one bp]
    apply abs_le.mpr; constructor <;> linarith only [hx.1,hx.2]
  · intro x hx
    refine ⟨(abs_of_nonneg β.nonneg).trans_le β.le_one,?_⟩
    rw [D₂,abs_div,abs_of_pos (sq_pos_of_pos bp)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply le_trans _ (le_max_left ..)
    apply bd
    constructor
    · apply (le_div_iff₀ bp).mpr; linarith only [hx.1]
    · apply (div_le_iff₀ bp).mpr; linarith only [hx.2]
  · rw [l.deriv_eq,deriv_const]
  · rw [r.deriv_eq,deriv_const]
end KS.Stability

