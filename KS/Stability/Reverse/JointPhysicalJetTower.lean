import KS.Stability.Reverse.JointPositiveJetTower
import KS.Stability.Reverse.JointPositiveJetRepresentatives
open Set MeasureTheory SchwartzMap LineDeriv
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- A common physical jet chart for the same real KS solution on the whole
positive strip. The real normalization is retained for the endpoint and
initial/source estimates of every Duhamel step. -/
theorem reverse_joint_physical_jet_tower (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (n : ℕ) (a T : ℝ≥0) (ap : 0<a) (at' : a≤T) :
    ∃ U : ℕ → C(Icc (a:ℝ) (T:ℝ),H2),
      jetRestarts (U n) (squareJetCurve U n) ∧
      ∀ s : Icc (a:ℝ) (T:ℝ),
        (∀ j≤n,∀ x,((iteratedDeriv j (physicalKSHeightSlope φ hφ s) x:ℝ):ℂ)=2*h2Representative0 (U j s) x) ∧
        (∀ x,((iteratedDeriv (n+1) (physicalKSHeightSlope φ hφ s) x:ℝ):ℂ)=2*h2Representative1 (U n s) x) ∧
        ContDiff ℝ n (physicalKSHeightSlope φ hφ s) := by
  let V := globalHeightRestriction T (globalHeight φ hφ)
  let u := heightSlopeTrajectory T V
  have H := globalHeight_schwartzIntegral φ hφ T
  have hu := heightSlope_mild_of_schwartzIntegral T φ V H
  obtain ⟨U,base,g,re⟩ := reverse_joint_positive_jet_tower T (h1D1 φ) u hu n a ap at'
  refine ⟨U,re,?_⟩
  intro s
  apply reverse_joint_jet_representatives
  · rw [base]
    exact reverse_joint_physical_slope_rep0 φ hφ a T ap at' s
  · exact fun i hi => g i hi s

theorem reverse_joint_physical_positive_jet_smooth (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {t : ℝ} (tp : 0<t) (n : ℕ) : ContDiff ℝ n (physicalKSHeightSlope φ hφ t) := by
  let T : ℝ≥0 := ⟨t,tp.le⟩
  obtain ⟨_,_,G⟩ := reverse_joint_physical_jet_tower φ hφ n T T tp le_rfl
  exact (G (h2TailStartTime le_rfl)).2.2
end KS.Stability

