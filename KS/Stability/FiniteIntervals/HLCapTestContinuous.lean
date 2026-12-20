import KS.Stability.FiniteIntervals.HLCapTestJets
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
theorem finite_HL_cap_test_continuous (f t y q m ρ w : ℝ) (hw : 0<w) :
    let ψ := hLCapTest f t y q m ρ
    let χ := hLCut t y w
    let ψt := fun (s _z : ℝ) => q-2*(s-t)/ρ
    let ψx := fun (_s z : ℝ) => m-2*(z-y)/ρ
    let χt := fun s z => deriv (fun v => χ v z) s
    let χx := fun s z => deriv (χ s) z
    Continuous (Function.uncurry ψ) ∧ Continuous (Function.uncurry χ) ∧
      Continuous (Function.uncurry ψt) ∧ Continuous (Function.uncurry ψx) ∧
      Continuous (Function.uncurry χt) ∧ Continuous (Function.uncurry χx) := by
  intro ψ χ ψt ψx χt χx
  obtain ⟨_,_,C⟩ := HL_cut_derivatives
  have cut (s z : ℝ) := C hw t y s z
  have cp : Continuous (Function.uncurry ψ) := by
      change Continuous (fun v : ℝ × ℝ => f+q*(v.1-t)+m*(v.2-y)-((v.1-t)^2+(v.2-y)^2)/ρ)
      fun_prop
  have ct : Continuous (fun v : ℝ × ℝ => (v.1-t)/w) := by fun_prop
  have cx : Continuous (fun v : ℝ × ℝ => (v.2-y)/w) := by fun_prop
  have b₀ := hLUnitBump.continuous
  have b₁ := (show ContDiff ℝ 2 (hLUnitBump : ℝ → ℝ) from hLUnitBump.contDiff).continuous_deriv (by simp)
  have Cχ : Continuous (Function.uncurry χ) := (b₀.comp ct).mul (b₀.comp cx)
  have T : Continuous (Function.uncurry χt) := by
      convert (((b₁.comp ct).div_const w).mul (b₀.comp cx)) using 1
      ext v
      exact (cut v.1 v.2).2.2.1.deriv
  have X : Continuous (Function.uncurry χx) := by
      convert ((b₀.comp ct).mul ((b₁.comp cx).div_const w)) using 1
      ext v
      exact (cut v.1 v.2).2.2.2.1.deriv
  have qt : Continuous (Function.uncurry ψt) := by change Continuous (fun v : ℝ × ℝ => q-2*(v.1-t)/ρ); fun_prop
  have mx : Continuous (Function.uncurry ψx) := by change Continuous (fun v : ℝ × ℝ => m-2*(v.2-y)/ρ); fun_prop
  exact ⟨cp,Cχ,qt,mx,T,X⟩

end KS.Stability
