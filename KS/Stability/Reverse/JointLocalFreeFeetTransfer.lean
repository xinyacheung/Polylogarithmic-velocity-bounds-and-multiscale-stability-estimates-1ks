import KS.Stability.DeepWings.ActualForesightOrder
open Set MeasureTheory
namespace KS.Stability

/-- Two actual short finite feet force a separation of two selected
long finite feet of the common earlier slice. The only value comparisons
read are at the four points inside the protected receiving rectangle. -/
theorem reverse_joint_local_free_feet_transfer (H H₀ : ℝ→ℝ)
    {l u a b h τ δ E x y v w : ℝ} (ab : a≤b) (hp : 0<h) (tp : 0<τ) (dp : 0<δ)
    (xy : x≤y) (hc : ContinuousOn H (Icc l u)) (hc₀ : ContinuousOn H₀ (Icc a b))
    (hv : v∈Icc l u) (hw : w∈Icc l u)
    (vl : ∀ z∈Icc l u,shallowForesightAction H h x v≤shallowForesightAction H h x z)
    (wr : ∀ z∈Icc l u,shallowForesightAction H h y w≤shallowForesightAction H h y z) :
    let F := finiteProtectedHLValue H l u h
    let G := finiteProtectedHLValue H₀ a b τ
    let p := (x-v)/h
    let q := (y-w)/h
    let e := 2*E/δ+δ/(2*h)+δ/(2*τ)
    (∀ z∈Icc (x-δ) (y+δ), |F z-G z|≤E) →
    ∃ α∈Icc a b,∃ β∈Icc a b,
      (∀ z∈Icc a b,shallowForesightAction H₀ τ (x-δ) α≤shallowForesightAction H₀ τ (x-δ) z) ∧
      (∀ z∈Icc a b,shallowForesightAction H₀ τ (y+δ) β≤shallowForesightAction H₀ τ (y+δ) z) ∧
      p-e≤(x-δ-α)/τ ∧ (y+δ-β)/τ≤q+e ∧
      y-x+2*δ+τ*(p-q-2*e)≤β-α := by
  intro F G p q e close
  have att (o : ℝ) : ∃ f∈Icc a b,∀ z∈Icc a b,
      shallowForesightAction H₀ τ o f≤shallowForesightAction H₀ τ o z := by
    have ct : ContinuousOn (shallowForesightAction H₀ τ o) (Icc a b) :=
      hc₀.add (((continuous_const.sub continuous_id).pow 2).div_const _).continuousOn
    obtain ⟨f,hf,hm⟩ := isCompact_Icc.exists_isMinOn ⟨a,le_rfl,ab⟩ ct
    exact ⟨f,hf,fun z hz => hm hz⟩
  obtain ⟨α,hα,αm⟩ := att (x-δ)
  obtain ⟨β,hβ,βm⟩ := att (y+δ)
  refine ⟨α,hα,β,hβ,αm,βm,?_⟩
  let vL := (x-δ-α)/τ
  let vR := (y+δ-β)/τ
  have f1 := actual_deep_wing_finite_foresight_support hp hc hv vl (x-δ)
  have f2 := actual_deep_wing_finite_foresight_support hp hc hw wr (y+δ)
  have g1 := actual_deep_wing_finite_foresight_support tp hc₀ hα αm x
  have g2 := actual_deep_wing_finite_foresight_support tp hc₀ hβ βm y
  change F (x-δ)≤F x+p*((x-δ)-x)+((x-δ)-x)^2/(2*h) at f1
  change F (y+δ)≤F y+q*((y+δ)-y)+((y+δ)-y)^2/(2*h) at f2
  change G x≤G (x-δ)+vL*(x-(x-δ))+(x-(x-δ))^2/(2*τ) at g1
  change G y≤G (y+δ)+vR*(y-(y+δ))+(y-(y+δ))^2/(2*τ) at g2
  have eq : e*δ=2*E+δ^2/(2*h)+δ^2/(2*τ) := by dsimp [e]; field_simp
  rw [show x-δ-x= -δ by ring,neg_sq] at f1
  rw [add_sub_cancel_left] at f2
  rw [sub_sub_cancel] at g1
  rw [show y-(y+δ)= -δ by ring,neg_sq] at g2
  have cl (z : ℝ) (hz : z∈Icc (x-δ) (y+δ)) := abs_le.mp (close z hz)
  have hL : p-e≤vL := (mul_le_mul_iff_left₀ dp).mp (by
    nlinarith only [f1,g1,eq,(cl x ⟨by linarith,by linarith⟩).2,
      (cl (x-δ) ⟨le_rfl,by linarith⟩).1])
  have hR : vR≤q+e := (mul_le_mul_iff_left₀ dp).mp (by
    nlinarith only [f2,g2,eq,(cl y ⟨by linarith,by linarith⟩).2,
      (cl (y+δ) ⟨by linarith,le_rfl⟩).1])
  refine ⟨hL,hR,?_⟩
  have il : vL*τ=x-δ-α := div_mul_cancel₀ _ tp.ne'
  have ir : vR*τ=y+δ-β := div_mul_cancel₀ _ tp.ne'
  nlinarith only [il,ir,mul_le_mul_of_nonneg_right hL tp.le,mul_le_mul_of_nonneg_right hR tp.le]
end KS.Stability
