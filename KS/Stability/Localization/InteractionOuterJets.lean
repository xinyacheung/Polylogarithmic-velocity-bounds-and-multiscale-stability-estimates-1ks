import KS.Stability.Localization.DyadicMassAndBending
open Set MeasureTheory Filter
namespace KS.Stability
/-- Simultaneous raw square moments on the doubled test interval. The only
data on the triply widened interval are zeroth and second square mass. -/
theorem local_interaction_outer_jets :
    ∃ C : ℝ,0≤C ∧ ∀ (u : ℝ→ℝ),ContDiff ℝ 2 u → ∀ (c B : ℝ),0<B →
    let m := ∫ x in c-6*B..c+6*B,(u x)^2
    let d := ∫ x in c-6*B..c+6*B,(deriv (deriv u) x)^2
    (∫ x in c-2*B..c+2*B,(u x)^2)≤m ∧
    (∫ x in c-2*B..c+2*B,(deriv u x)^2)≤Real.sqrt m*Real.sqrt d+(C/(2*B)^2/2)*m ∧
    (∫ x in c-2*B..c+2*B,(deriv (deriv u) x)^2)≤d := by
  obtain ⟨C,c0,S⟩ := local_first_jet_cutoff
  refine ⟨C,c0,?_⟩
  intro u su c B bp m d
  let w := fun x => hLUnitBump ((x-c)/(2*B))
  have D := S c (2*B) (by positivity)
  simp only [show 3*(2*B)=6*B by ring] at D
  obtain ⟨sw,nn,one,bounds,wa,wb,da,db⟩ := D
  have ab : c-6*B≤c+6*B := by linarith only [bp]
  have cd : c-2*B≤c+2*B := by linarith only [bp]
  have du := su.continuous_deriv (by norm_num)
  have dd := (su.deriv' : ContDiff ℝ 1 (deriv u)).continuous_deriv (by norm_num)
  have wide (f : ℝ→ℝ) (cf : Continuous f) (pos : ∀ x,0≤f x) := intervalIntegral.integral_mono_interval (μ:=volume) (f:=f)
    (show c-6*B≤c-2*B by linarith only [bp]) cd (show c+2*B≤c+6*B by linarith only [bp])
    (Eventually.of_forall pos) (cf.intervalIntegrable _ _)
  have low : (∫ x in c-2*B..c+2*B,(deriv u x)^2)≤∫ x in c-6*B..c+6*B,w x*(deriv u x)^2 := by
    calc _ = ∫ x in c-2*B..c+2*B,w x*(deriv u x)^2 := by
           apply intervalIntegral.integral_congr; rw [uIcc_of_le cd]; intro x hx; change _=w x*_; rw [show w x=1 from one x hx,one_mul]
         _ ≤ _ := wide _ (sw.continuous.mul (du.pow 2)) (fun x => mul_nonneg (nn x) (sq_nonneg _))
  have cut := local_first_jet_interpolation u w su sw ab bounds wa wb da db
  exact ⟨wide _ (su.continuous.pow 2) (fun _ => sq_nonneg _),low.trans cut,
    wide _ (dd.pow 2) (fun _ => sq_nonneg _)⟩
end KS.Stability