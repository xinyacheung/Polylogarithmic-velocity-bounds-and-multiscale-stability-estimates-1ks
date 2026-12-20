import KS.Stability.Localization.BoundaryActionLatePrice
open Set
namespace KS.Stability
/-- Uniform two-sided slope modulus, using approximate competitors
on the same finite parabolic boundary for both receivers. -/
theorem local_action_space_modulus (F : ℝ × ℝ → ℝ) (B : Set (ℝ × ℝ))
    (I : Set ℝ) (t a d O D : ℝ) (ap : 0<a) (dp : 0<d) (op : 0<O)
    (time : ∀ w∈B,w.1<t)
    (geo : ∀ x∈I,∀ w∈B,(a≤t-w.1 ∨ d≤|x-w.2|) ∧ |x-w.2|≤D)
    (osc : ∀ x∈I,∀ w∈B,F (t,x)-F w+1≤O)
    (dom : ∀ x∈I,∀ w∈B,F (t,x)≤F w+(x-w.2)^2/(2*(t-w.1)))
    (approach : ∀ x∈I,∀ η>0,∃ w∈B,F w+(x-w.2)^2/(2*(t-w.1))<F (t,x)+η) :
    let τ := min a (d^2/(2*O))
    ∀ x∈I,∀ y∈I,|F (t,y)-F (t,x)|≤(D*|y-x|+|y-x|^2/2)/τ := by
  intro τ
  have tp : 0<τ := lt_min ap (by positivity)
  have one (x : ℝ) (hx : x∈I) (y : ℝ) (hy : y∈I) :
      F (t,y)-F (t,x)≤(D*|y-x|+|y-x|^2/2)/τ := by
    by_contra! h
    let gap := F (t,y)-F (t,x)-(D*|y-x|+|y-x|^2/2)/τ
    have gp : 0<gap := sub_pos.mpr h
    let η := min 1 (gap/2)
    have ep : 0<η := lt_min zero_lt_one (by linarith)
    obtain ⟨w,hw,low⟩ := approach x hx η ep
    have c := osc x hx w hw
    have e1 : η≤1 := min_le_left _ _
    have eg : η≤gap/2 := min_le_right _ _
    have tm := local_action_late_time t w.1 x w.2 a d O (sub_pos.mpr (time w hw)) dp op
      (geo x hx w hw).1 (by linarith only [c,low,e1])
    have move := local_action_competitor_move t w.1 x w.2 y τ D tp tm (geo x hx w hw).2
    dsimp only [gap] at eg
    linarith only [eg,low,move,dom y hy w hw,h]
  intro x hx y hy
  rw [abs_le]
  refine ⟨?_,one x hx y hy⟩
  have b := one y hy x hx
  rw [abs_sub_comm x y] at b
  linarith only [b]
end KS.Stability