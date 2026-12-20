import KS.Stability.FiniteIntervals.ProtectedHLPressurePayment
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
noncomputable def hLPressureFlux (u psix : ℝ → ℝ) (x m V D ν η eps temp : ℝ) : ℝ :=
  let v := u x-m
  let P := (psix x-m)*v-(v^2+V)/2
  let G := v^3/3+D^2*v
  let K := v^4/12+D^2*v^2/2
  let H := (psix x-m)*K-v^5/15-D^2*v^3/3
  let g := v^3/6-V*v/2
  let c := 2*ν/(eps*temp)
  ν*(P*iteratedDeriv 2 u x)+c*(G*deriv u x)-(c/temp)*H+temp*η*(v*deriv u x)+η*g

theorem finite_HL_pressure_flux_identity {u wt psix : ℝ → ℝ} {x m V D ν η eps temp edge : ℝ}
    (hu : ContDiff ℝ 3 u) (hw : DifferentiableAt ℝ wt x) (hψ : DifferentiableAt ℝ psix x) :
    let J := fun y => hLPressureFlux u psix y m V D ν η eps temp
    finiteProtectedHLPressureBoundary u wt psix x m V D ν η eps temp edge=
      deriv (fun y => wt y*J y) x-edge*J x := by
  intro J
  let v := fun y => u y-m
  let P := fun y => (psix y-m)*v y-((v y)^2+V)/2
  let G := fun y => (v y)^3/3+D^2*v y
  let H := fun y => (psix y-m)*((v y)^4/12+D^2*(v y)^2/2)-(v y)^5/15-D^2*(v y)^3/3
  let g := fun y => (v y)^3/6-V*v y/2
  let c := 2*ν/(eps*temp)
  let f₁ := fun y => wt y*(P y*iteratedDeriv 2 u y)
  let f₂ := fun y => wt y*(G y*deriv u y)
  let f₃ := fun y => wt y*H y
  let f₄ := fun y => wt y*(v y*deriv u y)
  let f₅ := fun y => wt y*g y
  have du := hu.differentiable_iteratedDeriv 2 (by norm_num) x
  have ud : DifferentiableAt ℝ (deriv u) x := by simpa only [iteratedDeriv_one] using hu.differentiable_iteratedDeriv 1 (by norm_num) x
  have uv := hu.differentiable (by norm_num) x
  have f₁d : DifferentiableAt ℝ f₁ x := by dsimp [f₁,P,v]; fun_prop
  have f₂d : DifferentiableAt ℝ f₂ x := by dsimp [f₂,G,v]; fun_prop
  have f₃d : DifferentiableAt ℝ f₃ x := by dsimp [f₃,H,v]; fun_prop
  have f₄d : DifferentiableAt ℝ f₄ x := by dsimp [f₄,v]; fun_prop
  have f₅d : DifferentiableAt ℝ f₅ x := by dsimp [f₅,g,v]; fun_prop
  have hd := (((((f₁d.hasDerivAt.const_mul ν).fun_add (f₂d.hasDerivAt.const_mul c)).fun_sub
    (f₃d.hasDerivAt.const_mul (c/temp))).fun_add (f₄d.hasDerivAt.const_mul (temp*η))).fun_add (f₅d.hasDerivAt.const_mul η)).deriv
  have eq : (fun y => wt y*J y) = (fun y => ν*f₁ y+c*f₂ y-(c/temp)*f₃ y+temp*η*f₄ y+η*f₅ y) := by
    funext y
    dsimp [J,hLPressureFlux,f₁,f₂,f₃,f₄,f₅,v,P,G,H,g,c]; ring
  rw [eq,hd]
  change ν*deriv f₁ x+c*deriv f₂ x-(c/temp)*deriv f₃ x-ν*edge*P x*iteratedDeriv 2 u x+
    (c/temp)*edge*H x-c*edge*G x*deriv u x+temp*η*deriv f₄ x+η*deriv f₅ x-
    temp*η*edge*v x*deriv u x-η*edge*g x=_
  change _=_-edge*(ν*(P x*iteratedDeriv 2 u x)+c*(G x*deriv u x)-(c/temp)*H x+temp*η*(v x*deriv u x)+η*g x)
  ring
end KS.Stability
