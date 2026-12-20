import KS.Stability.Flanks.FlankProfileDerivativeSupport
import KS.Stability.Reverse.JointFlankCoreSlopes
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- All positive derivatives of the logarithmic reference have compact argument range,
so the constants used on growing physical cores are independent of their radii. -/
theorem reverse_joint_log_profile_jets {r₀ r₁ : ℝ} (h₀ : 0≤r₀) (h₁ : r₀<r₁)
    (hPos : 0<1-3*r₁^4/20) :
    let b := fun v => -(Real.log (flankReferenceProfile r₀ r₁ v))/2
    ContDiff ℝ (⊤ : ℕ∞) b ∧ ∀ n : ℕ,0<n → ∃ C : ℝ,0≤C ∧ ∀ x,|iteratedDeriv n b x|≤C := by
  intro b
  have pos (x : ℝ) : 0<flankReferenceProfile r₀ r₁ x := by
    have H := flankReferenceProfile_bounds h₀ h₁ hPos x
    exact H.1.trans_le H.2.1
  have cb : ContDiff ℝ (⊤ : ℕ∞) b := (((flankReferenceProfile_contDiff r₀ r₁).log (fun x => (pos x).ne')).neg).div_const 2
  refine ⟨cb,?_⟩
  intro n hn
  have hc := cb.continuous_iteratedDeriv n (by simp)
  have hk : IsCompact (Icc (-r₁) r₁) := isCompact_Icc
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 0,le_max_right _ _,fun x => ?_⟩
  rcases le_or_gt |x| r₁ with hx|hx
  · simpa only [Real.norm_eq_abs] using (hB x (abs_le.mp hx)).trans (le_max_left B 0)
  · have eq : b=ᶠ[𝓝 x] fun _ => -(Real.log (17/20))/2 := by
      filter_upwards [continuous_abs.continuousAt.tendsto.eventually (Ioi_mem_nhds hx)] with y hy
      dsimp only [b]
      rw [flankReferenceProfile_on_tail h₀ h₁ hy.le]
    rw [eq.iteratedDeriv_eq n,iteratedDeriv_const]
    simp [hn.ne',le_max_right B (0:ℝ)]
end KS.Stability
