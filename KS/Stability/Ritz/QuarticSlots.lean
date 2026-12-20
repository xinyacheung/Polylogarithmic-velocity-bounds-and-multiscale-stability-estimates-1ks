import KS.Stability.Reverse.JointQuarticWaveForm
open Set MeasureTheory
namespace KS.Stability
/-- The signed potential and first-derivative coefficient in the half-line
Ritz script agree exactly with the differential form of the frozen wave. -/
theorem shock_ritz_quartic_slots {r₀ r₁ : ℝ} (h₀ : 0≤r₀) (h₁ : r₀<r₁)
    (Φ : ℝ→ℝ) (cf : ContDiff ℝ 4 Φ) (range : ∀ x,|Φ x|≤r₀) (x : ℝ)
    (wave : iteratedDeriv 4 Φ x+Φ x*deriv Φ x=0) :
    let F:=fun z=>(Φ z)^4
    let G:=fun z=>(Φ z)^5
    let X : Fin 7→ℝ:=![Φ x,deriv Φ x,iteratedDeriv 2 Φ x,iteratedDeriv 3 Φ x,iteratedDeriv 4 Φ x,1,0]
    frozenWaveSlots (flankReferenceProfile r₀ r₁) X=
      (1-3*(Φ x)^4/20,(3/10)*iteratedDeriv 2 F x, -(3/40)*iteratedDeriv 4 F x-(1/2)*deriv Φ x+(3/40)*deriv G x) := by
  intro F G X
  let w:=fun z=>1-3*(Φ z)^4/20
  have H:=reverse_joint_quartic_wave_form h₀ h₁ Φ cf range x wave
  change _=(w x,-2*iteratedDeriv 2 w x,(iteratedDeriv 4 w x-deriv (w*Φ) x)/2) at H
  rw [H]
  have F4 : ContDiff ℝ 4 F:=cf.pow 4
  have G4 : ContDiff ℝ 4 G:=cf.pow 5
  have sw : w=fun z=>(1:ℝ)-(3/20:ℝ)*F z:=by funext z;dsimp [w,F];ring
  have pw : w*Φ=fun z=>Φ z-(3/20:ℝ)*G z:=by funext z;dsimp [w,G];ring
  have id (n : ℕ) (np : 0<n) (n4 : n≤4) : iteratedDeriv n w x= -(3/20:ℝ)*iteratedDeriv n F x:=by
    have c : ContDiff ℝ n F:=F4.of_le (by exact_mod_cast n4)
    rw [sw,iteratedDeriv_fun_sub contDiff_const.contDiffAt (contDiff_const.mul c).contDiffAt,
        iteratedDeriv_const_mul _ c.contDiffAt,iteratedDeriv_const,ite_eq_right np.ne']
    ring
  have slope : deriv (w*Φ) x=deriv Φ x-(3/20:ℝ)*deriv G x:=by
    rw [pw]
    exact ((cf.differentiable (by decide) x).hasDerivAt.sub ((G4.differentiable (by decide) x).hasDerivAt.const_mul (3/20))).deriv
  rw [id 2 (by decide) (by decide),id 4 (by decide) (by decide),slope]
  simp only [Prod.mk.injEq]; refine ⟨rfl,?_,?_⟩ <;> ring
end KS.Stability
