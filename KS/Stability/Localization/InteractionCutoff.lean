import KS.Stability.FiniteIntervals.HLEnergyCutoff
open Set
namespace KS.Stability
/-- Fixed old-interval polynomial test for the interaction. The actual
side flux vanishes at both finite endpoints, also after cubic-jet reduction. -/
theorem local_interaction_cutoff :
    ∃ C : ℝ, 1≤C ∧ ∀ (c B : ℝ),0<B →
      let X := fun y => (y-c)/B
      let ψ := fun y => finiteHLEnergyCutoff 0 (X y)
      let ψ' := fun y => finiteHLEnergyCutoff 1 (X y)/B
      let ψ'' := fun y => finiteHLEnergyCutoff 2 (X y)/B^2
      (∀ y,HasDerivAt ψ (ψ' y) y ∧ HasDerivAt ψ' (ψ'' y) y) ∧
      (∀ y∈Icc (c-B) (c+B),0≤ψ y ∧ |ψ y|≤C ∧ |ψ' y|≤C/B ∧ |ψ'' y|≤C/B^2) ∧
      (∀ y∈Icc (c-B/2) (c+B/2),1/16≤ψ y) ∧
      ψ (c-B)=0 ∧ ψ (c+B)=0 ∧ ψ' (c-B)=0 ∧ ψ' (c+B)=0 := by
  obtain ⟨C,c1,ck⟩ := finite_HL_energy_cutoff_bound
  refine ⟨C,c1,?_⟩
  intro c B bp X ψ ψ' ψ''
  have zero := finite_HL_energy_cutoff_edges 0 (by decide)
  have one := finite_HL_energy_cutoff_edges 1 (by decide)
  have endL : X (c-B)= -1 := by dsimp [X]; field_simp [bp.ne']; ring
  have endR : X (c+B)=1 := by dsimp [X]; field_simp [bp.ne']; ring
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro y
    have dX := ((hasDerivAt_id y).sub_const c).div_const B
    have d0 := (finite_HL_energy_cutoff_deriv 0 (by decide) (X y)).comp y dX
    have d1 := ((finite_HL_energy_cutoff_deriv 1 (by decide) (X y)).comp y dX).div_const B
    constructor
    · convert d0 using 1 <;> try rfl
      dsimp [ψ']; ring
    · convert d1 using 1 <;> try rfl
      dsimp [ψ'']; ring
  · intro y hy
    have loc : X y∈Icc (-1:ℝ) 1 :=
      ⟨(le_div_iff₀ bp).mpr (by linarith only [hy.1]),(div_le_iff₀ bp).mpr (by linarith only [hy.2])⟩
    refine ⟨finite_HL_energy_cutoff_nonneg _,ck 0 (by decide) _ loc,?_,?_⟩
    · dsimp only [ψ']; rw [abs_div,abs_of_pos bp]; exact div_le_div_of_nonneg_right (ck 1 (by decide) _ loc) bp.le
    · dsimp only [ψ'']; rw [abs_div,abs_of_pos (pow_pos bp 2)]; exact div_le_div_of_nonneg_right (ck 2 (by decide) _ loc) (pow_nonneg bp.le 2)
  · intro y hy
    apply finite_HL_energy_cutoff_core
    exact ⟨(le_div_iff₀ bp).mpr (by linarith only [hy.1]),(div_le_iff₀ bp).mpr (by linarith only [hy.2])⟩
  · dsimp only [ψ]; rw [endL,zero.1]
  · dsimp only [ψ]; rw [endR,zero.2]
  · dsimp only [ψ']; rw [endL,one.1,zero_div]
  · dsimp only [ψ']; rw [endR,one.2,zero_div]
end KS.Stability