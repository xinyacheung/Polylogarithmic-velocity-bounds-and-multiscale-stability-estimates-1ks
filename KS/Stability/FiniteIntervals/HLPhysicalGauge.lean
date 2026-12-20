import KS.Stability.FiniteIntervals.HLTrueRescale
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
theorem finite_HL_value_const (H : ℝ → ℝ) (hc : Continuous H)
    (c l u τ x : ℝ) (hlu : l≤u) :
    finiteProtectedHLValue (fun z => H z+c) l u τ x=finiteProtectedHLValue H l u τ x+c := by
  have act (z : ℝ) : shallowForesightAction (fun z => H z+c) τ x z=shallowForesightAction H τ x z+c := by
    unfold shallowForesightAction; ring
  have C : Continuous (shallowForesightAction H τ x) :=
    hc.add (((continuous_const.sub continuous_id).pow 2).div_const _)
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMinOn ⟨l,le_rfl,hlu⟩ C.continuousOn
  have hm' (z : ℝ) (hz : z∈Icc l u) : shallowForesightAction (fun z => H z+c) τ x y ≤
      shallowForesightAction (fun z => H z+c) τ x z := by rw [act,act]; gcongr; exact hm hz
  rw [finiteProtectedHLValue_eq_of_min hy hm',finiteProtectedHLValue_eq_of_min hy (fun z hz => hm hz),act]
theorem finite_HL_defect_epoch (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch a τ l u x : ℝ) (ha : 0<a) (hτ : 0<τ) (hlu : l≤u) :
    let Ha := physicalKSGalileanHeight φ hφ p a
    let H := physicalKSGalileanHeight φ hφ p epoch
    let shift := p*(a-epoch)
    H (a+τ) x-finiteProtectedHLValue (H a) l u τ x=
      Ha (a+τ) (shift+x)-finiteProtectedHLValue (Ha a) (shift+l) (shift+u) τ (shift+x) := by
  intro Ha H shift
  let c := p^2*(a-epoch)/2
  have eq (t z : ℝ) : H t z=Ha t (shift+z)+c := by
    unfold H Ha shift c physicalKSGalileanHeight
    rw [show p*(a-epoch)+z+p*(t-a)=z+p*(t-epoch) by ring]
    ring
  have hc : Continuous (Ha a) := continuous_iff_continuousAt.mpr (fun z =>
    (hasDerivAt_physicalKSGalileanHeight_space φ hφ p a a z ha).continuousAt)
  have hc' : Continuous (fun z => Ha a (shift+z)) := hc.comp (continuous_const.add continuous_id)
  have res := finite_HL_value_rescale (Ha a) hc shift 1 1 τ l u x (by norm_num) (by norm_num) hτ hlu
  simp only [one_pow,div_one,one_mul] at res
  rw [eq,show H a=(fun z => Ha a (shift+z)+c) from funext (eq a),
    finite_HL_value_const _ hc' _ _ _ _ _ hlu,res]
  ring
end KS.Stability