import KS.Stability.Localization.InteractionJointField
open Set MeasureTheory SchwartzMap
namespace KS.Stability
set_option maxHeartbeats 600000
/-- Joint estimates can always be justified on the actual shifted space
interval because the solution jets are evaluated there directly. -/
theorem local_slow_shift_joint (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L a b l h : ℝ} (lp : 0<L) (htime : ∀ t∈Icc a b,0<epoch+r^4*(L*t)) (v : ℝ) :
    let F := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let S := Icc a b ×ˢ Icc l h
    ContinuousOn (fun z : ℝ×ℝ => F z.1 (z.2+v)) S ∧
    ∀ i≤4,ContinuousOn (fun z : ℝ×ℝ => iteratedDeriv i (U z.1) (z.2+v)) S := by
  intro F U S
  let f := fun z : ℝ×ℝ => (z.1,z.2+v)
  have cf : Continuous f := continuous_fst.prodMk (continuous_snd.add continuous_const)
  have map : MapsTo f S (Icc a b ×ˢ Icc (l+v) (h+v)) := fun z hz =>
    ⟨hz.1,by dsimp only [f]; constructor <;> linarith only [hz.2.1,hz.2.2]⟩
  have H := local_slow_height_cont φ hφ (p:=p) (x₀:=x₀) (l:=l+v) (h:=h+v) lp htime
  constructor
  · change ContinuousOn ((Function.uncurry F) ∘ f) S
    exact ContinuousOn.comp (g:=Function.uncurry F) (f:=f) H cf.continuousOn map
  · intro i hi
    let j := fun z : ℝ×ℝ => iteratedDeriv i (U z.1) z.2
    have HJ : ContinuousOn j (Icc a b ×ˢ Icc (l+v) (h+v)) :=
      finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=l+v) (h:=h+v) htime i hi
    change ContinuousOn (j ∘ f) S
    exact ContinuousOn.comp (g:=j) (f:=f) HJ cf.continuousOn map
end KS.Stability