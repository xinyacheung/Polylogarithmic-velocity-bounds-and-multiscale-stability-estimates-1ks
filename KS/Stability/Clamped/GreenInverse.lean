import KS.Stability.PhysicalSpace.ActualClampedEnergySolution
open Set MeasureTheory
open scoped ContDiff
namespace KS.Stability

noncomputable def cellPrimitive (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0:ℝ)..x,f y

theorem cell_primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (cellPrimitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (μ := volume) 0 x)
    (hf.stronglyMeasurableAtFilter volume _) hf.continuousAt

theorem cell_primitive_smooth {f : ℝ → ℝ} {n : ℕ} (h : ContDiff ℝ n f) :
    ContDiff ℝ (n+1 : ℕ) (cellPrimitive f) := by
  have H := cell_primitive_deriv h.continuous
  rw [Nat.cast_add_one,contDiff_succ_iff_deriv]
  exact ⟨fun x => (H x).differentiableAt,by simp,by rwa [show deriv (cellPrimitive f)=f from funext (fun x => (H x).deriv)]⟩

noncomputable def cellGreen (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let C := cellPrimitive (cellPrimitive (cellPrimitive f))
  let D := cellPrimitive C
  D x+(C 1-3*D 1)*x^2+(2*D 1-C 1)*x^3

theorem clamped_green_inverse {f : ℝ → ℝ} (hf : Continuous f) :
    let g := cellGreen f
    ContDiff ℝ 4 g ∧ g 0=0 ∧ g 1=0 ∧ deriv g 0=0 ∧ deriv g 1=0 ∧ iteratedDeriv 4 g=f := by
  intro g
  let A := cellPrimitive f
  let B := cellPrimitive A
  let C := cellPrimitive B
  let D := cellPrimitive C
  have hA : ContDiff ℝ 1 A := cell_primitive_smooth (n := 0) (contDiff_zero.mpr hf)
  have hB : ContDiff ℝ 2 B := cell_primitive_smooth hA
  have hC : ContDiff ℝ 3 C := cell_primitive_smooth hB
  have hD : ContDiff ℝ 4 D := cell_primitive_smooth hC
  let a := C 1-3*D 1
  let b := 2*D 1-C 1
  have hg : ContDiff ℝ 4 g := by change ContDiff ℝ 4 (fun x : ℝ => D x+a*x^2+b*x^3); fun_prop
  let g1 := fun x : ℝ => C x+2*a*x+3*b*x^2
  let g2 := fun x : ℝ => B x+2*a+6*b*x
  let g3 := fun x : ℝ => A x+6*b
  have D1 (x : ℝ) : HasDerivAt g (g1 x) x := by
    have H := (((cell_primitive_deriv hC.continuous x).add (((hasDerivAt_id x).pow 2).const_mul a)).add (((hasDerivAt_id x).pow 3).const_mul b))
    convert H using 1 <;> first | rfl | (dsimp [g1,id_eq]; ring)
  have D2 (x : ℝ) : HasDerivAt g1 (g2 x) x := by
    have H := (((cell_primitive_deriv hB.continuous x).add ((hasDerivAt_id x).const_mul (2*a))).add (((hasDerivAt_id x).pow 2).const_mul (3*b)))
    convert H using 1 <;> first | rfl | (dsimp [g2,id_eq]; ring)
  have D3 (x : ℝ) : HasDerivAt g2 (g3 x) x := by
    have H := (((cell_primitive_deriv hA.continuous x).add_const (2*a)).add ((hasDerivAt_id x).const_mul (6*b)))
    convert H using 1 <;> first | rfl | (dsimp [g3,id_eq]; ring)
  have D4 (x : ℝ) : HasDerivAt g3 (f x) x := (cell_primitive_deriv hf x).add_const _
  have j1 : deriv g=g1 := funext (fun x => (D1 x).deriv)
  refine ⟨hg,?_,?_,?_,?_,?_⟩
  · simp [g,cellGreen,cellPrimitive]
  · change D 1+a*1^2+b*1^3=0; dsimp [a,b]; ring
  · rw [j1]; simp [g1,C,cellPrimitive]
  · rw [j1]; dsimp [g1,a,b]; ring
  · simp only [iteratedDeriv_succ,iteratedDeriv_zero,j1,
      show deriv g1=g2 from funext (fun x => (D2 x).deriv),
      show deriv g2=g3 from funext (fun x => (D3 x).deriv),
      show deriv g3=f from funext (fun x => (D4 x).deriv)]

end KS.Stability