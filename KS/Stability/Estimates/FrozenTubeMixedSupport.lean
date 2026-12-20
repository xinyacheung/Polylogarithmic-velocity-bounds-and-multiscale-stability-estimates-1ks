import KS.Stability.Estimates.ClippedTubeMixedSupport
import KS.Stability.Estimates.InheritedWallBranches

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

theorem MixedWallSupport.add {lc dc lm dm : ℝ} {f g : C(ℝ,ℝ)}
    (hf : MixedWallSupport lc dc lm dm f) (hg : MixedWallSupport lc dc lm dm g) :
    MixedWallSupport lc dc lm dm (f+g) := by
  intro x hx hn
  simp only [ContinuousMap.add_apply,hf x hx hn,hg x hx hn,add_zero]

theorem tube_profile_left_zero (lc dc center w : ℝ) (hc : 0<dc) (hw : 0<w)
    (hl : lc≤center-3*w) (ψ : C(ℝ,ℝ)) (hψ : ∀ z,2 < |z| → ψ z=0) :
    ∀ y≤0,tubeProfilePullback ψ lc dc center w y=0 := by
  intro y hy
  apply hψ
  have hg : dc*y≤0 := mul_nonpos_of_nonneg_of_nonpos hc.le hy
  have hh : (lc+dc*y-center)/w < -2 := (div_lt_iff₀ hw).mpr (by linarith)
  exact lt_of_lt_of_le (by linarith : 2< -((lc+dc*y-center)/w)) (neg_le_abs _)

theorem tube_profile_right_zero (lc dc center w : ℝ) (hc : 0<dc) (hw : 0<w)
    (hr : center+3*w≤lc+dc) (ψ : C(ℝ,ℝ)) (hψ : ∀ z,2 < |z| → ψ z=0) :
    ∀ y≥1,tubeProfilePullback ψ lc dc center w y=0 := by
  intro y hy
  apply hψ
  have hg : dc≤dc*y := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hy hc.le
  have hh : 2<(lc+dc*y-center)/w := (lt_div_iff₀ hw).mpr (by linarith)
  exact hh.trans_le (le_abs_self _)

/-- Freeze the profile at one time, then test it at ANOTHER time on the
same inherited/artificial branch. This is the cross-time qualification
needed by the moving-dual-test lemma; diagonal mixed support alone does
not suffice. Multiplication by any continuous factor covers the polynomial
reference-velocity factors in actual time derivatives of the cutoff. -/
theorem frozen_tube_mixed_support
    (lc0 dc0 center0 w lc dc lm dm : ℝ) (hc0 : 0<dc0) (hc : 0<dc) (hw : 0<w)
    (hl : lc=lm ∨ lc0≤center0-3*w)
    (hr : lc+dc=lm+dm ∨ center0+3*w≤lc0+dc0)
    (ψ : C(ℝ,ℝ)) (hψ : ∀ z,2 < |z| → ψ z=0) (factor : C(ℝ,ℝ)) :
    MixedWallSupport lc dc lm dm
      (tubeProfilePullback ψ lc0 dc0 center0 w*factor) := by
  apply MixedWallSupport.mul
  apply mixed_support_of_sides hc
  · exact hl.imp_right (fun h => tube_profile_left_zero lc0 dc0 center0 w hc0 hw h ψ hψ)
  · exact hr.imp_right (fun h => tube_profile_right_zero lc0 dc0 center0 w hc0 hw h ψ hψ)

end KS.Stability
