import KS.Stability.FiniteIntervals.HLActualCapMass
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
theorem finite_HL_cap_test_jets (f t y q m ρ s z : ℝ) :
    let ψ := hLCapTest f t y q m ρ
    HasDerivAt (fun v => ψ v z) (q-2*(s-t)/ρ) s ∧
    HasDerivAt (ψ s) (m-2*(z-y)/ρ) z ∧
    HasDerivAt (fun v => m-2*(v-y)/ρ) (-2/ρ) z := by
  intro ψ
  constructor
  · have H := ((((hasDerivAt_id s).sub_const t).const_mul q).const_add f).add_const (m*(z-y))
    have K := (((((hasDerivAt_id s).sub_const t).pow 2).add_const ((z-y)^2)).div_const ρ)
    apply (H.fun_sub K).congr_deriv; simp
  constructor
  · have H := (((hasDerivAt_id z).sub_const y).const_mul m).const_add (f+q*(s-t))
    have K := (((((hasDerivAt_id z).sub_const y).pow 2).const_add ((s-t)^2)).div_const ρ)
    apply (H.fun_sub K).congr_deriv; simp
  · apply ((hasDerivAt_const z m).fun_sub ((((hasDerivAt_id z).sub_const y).const_mul 2).div_const ρ)).congr_deriv; simp [neg_div]

theorem finite_HL_cut_boundary (t y w : ℝ) (hw : 0<w) :
    (∀ z,hLCut t y w (t-3*w) z=0 ∧ hLCut t y w (t+3*w) z=0) ∧
    (∀ s,hLCut t y w s (y-3*w)=0 ∧ hLCut t y w s (y+3*w)=0) := by
  have B (x : ℝ) : hLUnitBump ((x-3*w-x)/w)=0 ∧ hLUnitBump ((x+3*w-x)/w)=0 := by
    have one : (x-3*w-x)/w= -3 := (div_eq_iff hw.ne').mpr (by ring)
    have two : (x+3*w-x)/w=3 := (div_eq_iff hw.ne').mpr (by ring)
    rw [one,two]
    constructor <;> apply hLUnitBump.zero_of_le_dist <;> change (2:ℝ)≤dist _ 0 <;> norm_num [Real.dist_eq]
  constructor
  · intro z; simp only [hLCut,(B t).1,(B t).2,zero_mul, and_self]
  · intro s; simp only [hLCut,(B y).1,(B y).2,mul_zero, and_self]
end KS.Stability



