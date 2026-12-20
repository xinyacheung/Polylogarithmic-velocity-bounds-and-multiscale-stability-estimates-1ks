import KS.Stability.Clamped.ReverseAffineMovingWeight
import KS.Stability.Estimates.MovingPhysicalExponentialForm
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Factor the physical scalar at a fixed time in both the genuine
energy row and its derivative, retaining the chart velocity exactly. -/
theorem reverse_moving_tilt_normalization {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M f) (F : ℝ → CellL2)
    (A B C D r β κ u : ℝ) (hβ : C+D*r=2*β) (hB : B= -2*κ*(v-u)) (hD : D= -2*κ*e) :
    let q := restrictTriple (affineTimeTest A B C D r)
    let w := restrictTriple (affineTimeTestD A B C D r)
    let t := projIcc 0 T.val T.property r
    let p := W.agePath t
    let z := W.ageCurvature r
    let dp := cellVolterra z
    let m := Real.exp (A+B*r)
    let wt : C(ℝ,ℝ) := ⟨fun y => (-2*κ*(v+e*y-u))*Real.exp ((2*β)*y),by fun_prop⟩
    reverseTestEnergy W r q=m*‖cellExp β p‖^2 ∧
    reverseTestRate W F r q+reverseTestEnergy W r w=
      m*(2*inner ℝ (F r) (cellExp (2*β) z+(4*β) • cellExp (2*β) dp+(4*β^2) • cellExp (2*β) p)+
        inner ℝ p (cellMulC wt p)) := by
  intro q w t p z dp m wt
  let j := affineTimeTest A B C D r
  let dj := affineTimeTestD A B C D r
  have hj : j 0=m • cellExpC (2*β) := by
    ext y
    change Real.exp (A+B*r+(C+D*r)*y)=Real.exp (A+B*r)*Real.exp ((2*β)*y)
    rw [hβ,Real.exp_add]
  have h₁ : j 1=(2*β) • j 0 := by change (C+D*r) • j 0=_; rw [hβ]
  have h₂ : j 2=(2*β)^2 • j 0 := by change (C+D*r)^2 • j 0=_; rw [hβ]
  have hw : dj 0=m • wt := by
    ext y
    change (B+D*y)*Real.exp (A+B*r+(C+D*r)*y)=m*((-2*κ*(v+e*y-u))*Real.exp ((2*β)*y))
    rw [hβ,Real.exp_add]
    dsimp [m]
    rw [hB,hD]
    ring
  constructor
  · change inner ℝ p (cellMulC (j 0) p)=_
    rw [hj,mulC_smul,inner_smul_right,← real_inner_self_eq_norm_sq, exp_inner]
    rfl
  · change 2*inner ℝ (F r) (cellMulC (j 0) z)+4*inner ℝ (F r) (cellMulC (j 1) dp)+
      2*inner ℝ (F r) (cellMulC (j 2) p)+inner ℝ p (cellMulC (dj 0) p)=_
    rw [h₁,h₂,hw,hj]
    simp only [mulC_smul,inner_add_right,inner_smul_right,cellExp]
    ring
end KS.Stability