import KS.Stability.Reverse.C1DeepAbsorption
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Uniform stopping threshold leaving a fixed half of the negative depth
potential after the measured upward excursion and the true foot source. -/
theorem finite_HL_upward_depth_margin {α κ : ℝ} (ha : 0<α) (hE : 0<4/3-α-2*κ) (E₀ : ℝ)
    (ep : 0≤E₀) : ∃ m : ℝ,1<m ∧ ∀ V,m≤V →
    let q:=4/3-α-2*κ
    let b:=V^(q/4)/8
    2*b^3=V^(1-3*(α+2*κ)/4)/256 ∧
    b^4+4-V^q/256+E₀*V^(-2/3-α)≤-(V^q)/512 := by
  obtain ⟨m,large⟩:=eventually_atTop.1 ((tendsto_rpow_atTop hE).eventually (eventually_ge_atTop (1024*(4+E₀))))
  refine ⟨max 2 m,by linarith only [le_max_left (2:ℝ) m],?_⟩
  intro V high q b
  have v1 : 1≤V:=by linarith only [le_max_left (2:ℝ) m,high]
  have vp:=zero_lt_one.trans_le v1
  have big:=large V ((le_max_right ..).trans high)
  have pay:=mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos v1 (show -2/3-α≤0 by linarith)) ep
  have bp (k : ℕ) : b^k=V^((q/4)*(k:ℝ))/8^k := by
    dsimp only [b];rw [div_pow,←Real.rpow_natCast (V^(q/4)) k,←Real.rpow_mul vp.le]
  constructor
  · rw [bp,show q/4*((3:ℕ):ℝ)=1-3*(α+2*κ)/4 by dsimp only [q];ring]
    ring
  · rw [bp,show q/4*((4:ℕ):ℝ)=q by ring]
    change 1024*(4+E₀)≤V^q at big
    nlinarith only [big,pay,Real.rpow_nonneg vp.le q]
end KS.Stability