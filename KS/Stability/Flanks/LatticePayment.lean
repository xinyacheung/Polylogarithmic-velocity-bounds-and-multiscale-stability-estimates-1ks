import KS.Stability.Flanks.LatticePartition
import KS.Stability.Reverse.JointIMSScalePayment
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem macro_flank_lattice_payment {α κ δ ε : ℝ} (ep : 0<ε) (gap : α+2*κ<4*δ) :
    ∃ m : ℝ,1≤m ∧ ∀ V≥m,∀ l r : ℝ,
      let R:=V^(-1/3+δ)
      let I:=Finset.Icc (⌊l/R⌋-1) (⌊r/R⌋+1)
      let χ:=macroFlankLatticeHat R
      (∀ i∈I,ContDiff ℝ 2 (χ i) ∧ HasCompactSupport (χ i) ∧ ∀ x,χ i x≠0 → |x-i*R|<R) ∧
      ∃ s₂ s₄ : ℝ,0≤s₂ ∧ 2*s₄+25*s₂^2/ε+4*ε*s₂^2≤(V^(4/3-α-2*κ)/512)/2 ∧
      ∀ x∈Icc l r,(∑ i∈I,(χ i x)^2)=1 ∧
        (∑ i∈I,(deriv (χ i) x)^2)≤s₂ ∧ (∑ i∈I,(deriv (deriv (χ i)) x)^2)≤s₄ := by
  obtain ⟨B,hB,part⟩:=macro_flank_lattice_partition
  obtain ⟨m,hm,pay⟩:=reverse_joint_ims_scale_payment (C:=12*B^2) (by positivity) ep gap
  refine ⟨m,hm,?_⟩
  intro V high l r R I χ
  have rp : 0<R:=Real.rpow_pos_of_pos (zero_lt_one.trans_le (hm.trans high)) _
  obtain ⟨cuts,jet⟩:=part R rp l r
  let s₂:=3*(B/R)^2
  let s₄:=3*(B/R^2)^2
  have sp : 0≤s₂:=by positivity
  have u : 2*s₂≤(12*B^2)*(R⁻¹)^2:=by
    dsimp only [s₂];rw [div_eq_mul_inv,mul_pow]
    nlinarith only [mul_nonneg (sq_nonneg B) (sq_nonneg R⁻¹)]
  have v : 4*s₄≤(12*B^2)*(R⁻¹)^4:=by
    dsimp only [s₄];rw [div_eq_mul_inv,←inv_pow];ring_nf
    exact le_rfl
  have H:=pay V high (2*s₂) (4*s₄) (by positivity) u v
  refine ⟨cuts,s₂,s₄,sp,?_,jet⟩
  simp only [div_eq_mul_inv] at H ⊢
  linarith only [H]
end KS.Stability
