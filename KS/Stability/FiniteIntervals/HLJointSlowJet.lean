import KS.Stability.FiniteIntervals.ProtectedHLSlowHeight
import KS.Stability.PhysicalSpace.ActualNormalizedCutoffFourier
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Joint continuity of the four physical scaled jets on each actual
rectangle, including positive times at both real endpoints. -/
theorem finite_HL_joint_slow_jet (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p s x₀ r L a b l h : ℝ} (ht : ∀ t∈Icc a b,0<s+r^4*(L*t)) (n : ℕ) (hn : n≤4) :
    let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L
    ContinuousOn (fun z : ℝ × ℝ => iteratedDeriv n (U z.1) z.2) (Icc a b ×ˢ Icc l h) := by
  intro U
  let pair := fun z : ℝ × ℝ => (s+r^4*(L*z.1),x₀+r*(L*z.2)+p*((s+r^4*(L*z.1))-s))
  have cp : Continuous pair := by dsimp [pair]; fun_prop
  have maps : MapsTo pair (Icc a b ×ˢ Icc l h) (Ioi 0 ×ˢ (univ : Set ℝ)) :=
    fun z hz => ⟨ht z.1 hz.1,mem_univ _⟩
  have H := (physicalKS_slope_joint_jet φ hφ n hn).comp cp.continuousOn maps
  rcases Nat.eq_zero_or_pos n with rfl|hp
  · simp only [iteratedDeriv_zero] at H ⊢
    exact (continuousOn_const (c:=r^3)).mul (H.sub (continuousOn_const (c:=p)))
  · apply ((continuousOn_const (c:=L^n*r^(n+3))).mul H).congr
    intro z hz
    let V := physicalKSNormalizedVelocity φ hφ p s x₀ r (L*z.1)
    have hc : ContDiff ℝ 4 V := physicalKSNormalizedVelocity_space_smooth φ hφ (ht z.1 hz.1)
    have scale := congrFun (iteratedDeriv_comp_const_mul
      (hc.of_le (show (n : ℕ∞ω)≤4 by exact_mod_cast hn)) L) z.2
    change iteratedDeriv n (U z.1) z.2=L^n*iteratedDeriv n V (L*z.2) at scale
    change iteratedDeriv n (U z.1) z.2 = L^n*r^(n+3)*iteratedDeriv n (physicalKSHeightSlope φ hφ (pair z).1) (pair z).2
    rw [scale]
    have pos := physicalKS_normalized_positive_jet_scaling φ hφ (p:=p) (x₀:=x₀) (ht z.1 hz.1) n hp hn (L*z.2)
    change iteratedDeriv n V (L*z.2)=_ at pos
    rw [pos]; dsimp [pair]; ring
end KS.Stability

