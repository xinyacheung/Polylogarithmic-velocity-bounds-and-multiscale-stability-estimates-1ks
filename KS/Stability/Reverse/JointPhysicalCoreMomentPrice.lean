import KS.Stability.Reverse.JointPhysicalCoreMomentScale
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace KS.Stability

/-- All five moments used by the strong-core comparison have exactly their scaling
powers, even with a logarithmically growing normalized core. -/
theorem reverse_joint_physical_core_moment_price {κ C : ℝ} (hk : 0<κ) (cp : 0≤C)
    (p m : ℕ) (p₃ : p≤3) (pm : p+1≤m) :
    ∃ B : ℝ,0≤B ∧ ∀ (k H δ ξ : ℝ),0<k → 1≤H → 0≤δ → H^4*δ^2≤1 →
      ∀ (W : ℝ → ℝ),Continuous W →
      let l := ξ-H/k
      let u := ξ+H/k
      (∀ x∈Icc l u,W x≤C*k^m*(Real.exp (-(κ*|k*(x-ξ)|))+δ)^2) →
      (∫ x in l..u,W x*|x-ξ|^p)≤B*k^(m-(p+1)) := by
  obtain ⟨B,hB,T⟩ := reverse_joint_physical_core_moment_scale hk p m
  refine ⟨C*(B+4),mul_nonneg cp (by positivity),?_⟩
  intro k H δ ξ kp hH dp small W cw l u bound
  have K := T k H δ C ξ kp (zero_le_one.trans hH) dp cp W cw bound
  have Hm : H^(p+1)≤H^4 := pow_le_pow_right₀ hH (by omega)
  have S : H^(p+1)*δ^2≤1 := (mul_le_mul_of_nonneg_right Hm (sq_nonneg _)).trans small
  have b := mul_le_mul_of_nonneg_left (show B+4*H^(p+1)*δ^2≤B+4 by linarith only [S]) (mul_nonneg cp (pow_nonneg kp.le m))
  apply le_of_mul_le_mul_left _ (pow_pos kp (p+1))
  have eq : k^(p+1)*k^(m-(p+1))=k^m := by rw [←pow_add]; congr 1; omega
  calc
    _ ≤ _ := K
    _ ≤ _ := b
    _ = _ := by rw [←eq]; ring
end KS.Stability
