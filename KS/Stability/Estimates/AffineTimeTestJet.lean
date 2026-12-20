import KS.Stability.JointWalls.WallProfileTimeDerivative
import KS.Stability.Estimates.SpatialTestPair
import Mathlib.Analysis.Calculus.Deriv.Prod
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- For q(t,y)=exp(A+Bt+(C+Dt)y), the spatial jet of its time
derivative is computed on the same reference cell. -/
noncomputable def affineTimeTest (A B C D t : ℝ) : Fin 3 → C(ℝ,ℝ) :=
  let φ : C(ℝ,ℝ) := ⟨fun y => Real.exp (A+B*t+(C+D*t)*y),by fun_prop⟩
  ![φ,(C+D*t) • φ,(C+D*t)^2 • φ]
noncomputable def affineTimeTestD (A B C D t : ℝ) : Fin 3 → C(ℝ,ℝ) :=
  let φ := affineTimeTest A B C D t 0
  let c : C(ℝ,ℝ) := ⟨fun y => B+D*y,by fun_prop⟩
  let β := C+D*t
  ![c*φ,(D • φ)+β • (c*φ),(2*β*D) • φ+β^2 • (c*φ)]
noncomputable def restrictTriple (j : Fin 3 → C(ℝ,ℝ)) : SpatialTestCoefficients :=
  fun i => (j i).comp ⟨Subtype.val,continuous_subtype_val⟩
theorem affine_time_test_qualified (A B C D t : ℝ) :
    let q := affineTimeTest A B C D t
    let r := affineTimeTestD A B C D t
    (∀ y,HasDerivAt (q 0) (q 1 y) y) ∧ (∀ y,HasDerivAt (q 1) (q 2 y) y) ∧
    (∀ y,HasDerivAt (r 0) (r 1 y) y) ∧ (∀ y,HasDerivAt (r 1) (r 2 y) y) := by
  intro q r
  let β := C+D*t
  let b := A+B*t
  let ψ := fun y : ℝ => Real.exp (b+β*y)
  have he (y : ℝ) : HasDerivAt ψ (β*ψ y) y := by
    simpa [ψ,mul_comm] using (((hasDerivAt_id y).const_mul β).const_add b).exp
  have hc (y : ℝ) : HasDerivAt (fun y : ℝ => B+D*y) D y := by
    simpa using (((hasDerivAt_id y).const_mul D).const_add B)
  refine ⟨he,?_,?_,?_⟩
  · intro y
    change HasDerivAt (fun x => β*ψ x) (β^2*ψ y) y
    convert (he y).const_mul β using 1; ring
  · intro y
    change HasDerivAt (fun x => (B+D*x)*ψ x) (D*ψ y+β*((B+D*y)*ψ y)) y
    convert (hc y).mul (he y) using 1; ring
  · intro y
    change HasDerivAt (fun x => D*ψ x+β*((B+D*x)*ψ x)) (2*β*D*ψ y+β^2*((B+D*y)*ψ y)) y
    convert ((he y).const_mul D).add (((hc y).mul (he y)).const_mul β) using 1; ring
theorem affine_time_test_time_jet (A B C D t y : ℝ) :
    ∀ i : Fin 3,HasDerivAt (fun r => affineTimeTest A B C D r i y) (affineTimeTestD A B C D t i y) t := by
  let ψ := fun r : ℝ => Real.exp (A+B*r+(C+D*r)*y)
  let β := fun r : ℝ => C+D*r
  have hβ : HasDerivAt β D t := by simpa [β] using (((hasDerivAt_id t).const_mul D).const_add C)
  have he : HasDerivAt ψ ((B+D*y)*ψ t) t := by
    have H := ((((hasDerivAt_id t).const_mul B).const_add A).add (hβ.mul_const y)).exp
    convert H using 1 <;> dsimp [ψ,β]; ring
  intro i
  fin_cases i
  · exact he
  · change HasDerivAt (fun r => β r*ψ r) (D*ψ t+β t*((B+D*y)*ψ t)) t
    exact hβ.mul he
  · change HasDerivAt (fun r => β r^2*ψ r) (2*β t*D*ψ t+(β t)^2*((B+D*y)*ψ t)) t
    convert (hβ.pow 2).mul he using 1; simp only [Pi.pow_apply]; ring
theorem affine_time_test_compact_jet (A B C D : ℝ) :
    let q := fun t => restrictTriple (affineTimeTest A B C D t)
    let w := fun t => restrictTriple (affineTimeTestD A B C D t)
    Continuous w ∧ ∀ t,HasDerivAt q (w t) t := by
  intro q w
  have hw (i : Fin 3) : Continuous (fun t => w t i) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    fin_cases i <;> change Continuous (fun z : ℝ × Icc (0:ℝ) 1 => _) <;>
      dsimp [w,restrictTriple,affineTimeTestD,affineTimeTest,Function.uncurry] <;> fun_prop
  refine ⟨continuous_pi hw,?_⟩
  intro t
  apply hasDerivAt_pi.mpr
  intro i
  apply wall_profile_time_derivative (fun t => q t i) (fun t => w t i) (t-1) (t+1) t
    ⟨by linarith,by linarith⟩ (hw i)
  intro r _ y
  exact affine_time_test_time_jet A B C D r y.val i
end KS.Stability
