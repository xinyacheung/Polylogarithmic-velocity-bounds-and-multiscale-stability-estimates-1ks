import KS.Stability.Reverse.JointPhysicalCoreMomentPrice
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace KS.Stability

/-- Absorbable comparison norm for a matched strong core, with dimensional free
value and slope traces and the reference curvature. All constants precede the core. -/
theorem reverse_joint_strong_core_reference_price {κ C : ℝ} (hk : 0<κ) (c₀ : 0≤C) :
    ∃ B : ℝ,0≤B ∧ ∀ (k H δ ξ : ℝ),0<k → 1≤H → 0≤δ → H^4*δ^2≤1 →
      ∀ (U V : ℝ → ℝ),Continuous U → Continuous V →
      let l := ξ-H/k
      let u := ξ+H/k
      let d := fun x => |x-ξ|
      let tail := fun x => (Real.exp (-(κ*|k*(x-ξ)|))+δ)^2
      (∀ x∈Icc l u,U x≤C*k^4*tail x) → (∀ x∈Icc l u,V x≤C*k^2*tail x) →
      ∀ (X A D E : ℝ),0≤E →
      X≤3*(∫ x in l..u,U x)*A^2+
        (6*(∫ x in l..u,U x*(d x)^2)+2*(∫ x in l..u,V x))*D^2+
        (6+6*(∫ x in l..u,U x*(d x)^3)+2*(∫ x in l..u,V x*d x))*E →
      X≤B*(k^3*A^2+k*D^2+E) := by
  obtain ⟨B₀,b₀,t₀⟩ := reverse_joint_physical_core_moment_price hk c₀ 0 4 (by decide) (by decide)
  obtain ⟨B₁,b₁,t₁⟩ := reverse_joint_physical_core_moment_price hk c₀ 2 4 (by decide) (by decide)
  obtain ⟨B₂,b₂,t₂⟩ := reverse_joint_physical_core_moment_price hk c₀ 0 2 (by decide) (by decide)
  obtain ⟨B₃,b₃,t₃⟩ := reverse_joint_physical_core_moment_price hk c₀ 3 4 (by decide) (by decide)
  obtain ⟨B₄,b₄,t₄⟩ := reverse_joint_physical_core_moment_price hk c₀ 1 2 (by decide) (by decide)
  let B := max (3*B₀) (max (6*B₁+2*B₂) (6+6*B₃+2*B₄))
  refine ⟨B,(mul_nonneg (by norm_num) b₀).trans (le_max_left _ _),?_⟩
  intro k H δ ξ kp hH dp small U V cu cv l u d tail hu hv X A D E ep Xb
  have I₀ := t₀ k H δ ξ kp hH dp small U cu hu
  have I₁ := t₁ k H δ ξ kp hH dp small U cu hu
  have I₂ := t₂ k H δ ξ kp hH dp small V cv hv
  have I₃ := t₃ k H δ ξ kp hH dp small U cu hu
  have I₄ := t₄ k H δ ξ kp hH dp small V cv hv
  change (∫ x in l..u,U x*(d x)^0)≤B₀*k^3 at I₀
  change (∫ x in l..u,U x*(d x)^2)≤B₁*k^1 at I₁
  change (∫ x in l..u,V x*(d x)^0)≤B₂*k^1 at I₂
  change (∫ x in l..u,U x*(d x)^3)≤B₃*k^0 at I₃
  change (∫ x in l..u,V x*(d x)^1)≤B₄*k^0 at I₄
  simp only [pow_zero,pow_one,mul_one] at I₀ I₁ I₂ I₃ I₄
  have K₀ : 3*B₀≤B := le_max_left _ _
  have K₁ : 6*B₁+2*B₂≤B := (le_max_left _ _).trans (le_max_right _ _)
  have K₂ : 6+6*B₃+2*B₄≤B := (le_max_right _ _).trans (le_max_right _ _)
  have h₀ : 3*(∫ x in l..u,U x)≤B*k^3 := by linarith only [I₀,mul_le_mul_of_nonneg_right K₀ (pow_nonneg kp.le 3)]
  have h₁ : 6*(∫ x in l..u,U x*d x^2)+2*(∫ x in l..u,V x)≤B*k := by linarith only [I₁,I₂,mul_le_mul_of_nonneg_right K₁ kp.le]
  have h₂ : 6+6*(∫ x in l..u,U x*d x^3)+2*(∫ x in l..u,V x*d x)≤B := by linarith only [I₃,I₄,K₂]
  linarith only [Xb,mul_le_mul_of_nonneg_right h₀ (sq_nonneg A),mul_le_mul_of_nonneg_right h₁ (sq_nonneg D),mul_le_mul_of_nonneg_right h₂ ep]
end KS.Stability
