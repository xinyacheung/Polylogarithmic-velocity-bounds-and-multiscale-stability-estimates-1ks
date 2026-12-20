import KS.Stability.Clamped.PhysicalSections
open Set MeasureTheory
open scoped NNReal
namespace KS.Stability
variable {n : ℕ}

theorem orthogonal_section_mass (b : Fin n → ℝ → ℝ) (hb : ∀ i, Continuous (b i))
    (hGram : ∀ i j,(∫ y in (0:ℝ)..1,b j y*b i y) = if i=j then 1 else 0)
    (c : Fin n → ℝ) :
    (∫ y in (0:ℝ)..1,(∑ i,c i*b i y)^2) = ∑ i,(c i)^2 := by
  let G := fun i j y => c i*c j*(b j y*b i y)
  have hc (i j : Fin n) : Continuous (G i j) := continuous_const.mul ((hb j).mul (hb i))
  have eq (y : ℝ) : (∑ i,c i*b i y)^2=∑ i,∑ j,G i j y := by
    rw [sq,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; dsimp [G]; ring
  simp_rw [eq]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (continuous_finsetSum _ (fun j _ => hc i j)).intervalIntegrable ..)]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hc i j).intervalIntegrable ..)]
  simp [G,intervalIntegral.integral_const_mul,hGram,sq]

theorem coefficient_energy_derivative (X : ℝ → Fin n → ℝ) (t : ℝ) (Y : Fin n → ℝ)
    (h : ∀ i,HasDerivAt (fun r => X r i) (Y i) t) :
    HasDerivAt (fun r => ∑ i,(X r i)^2) (2*∑ i,X t i*Y i) t := by
  have H := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (h i).mul (h i))
  simpa only [sq,Pi.mul_apply,Finset.mul_sum,two_mul,mul_comm (Y _) (X t _)] using H

theorem section_integrated_energy (T k : ℝ) (hT : 0 ≤ T) (E D : ℝ → ℝ)
    (G : C(ℝ,ℝ)) (h : ∀ t ∈ Icc 0 T,HasDerivAt E (D t) t)
    (hineq : ∀ t ∈ Icc 0 T,D t + G t ≤ k*E t) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Real.exp (-k*t)*E t + (∫ u in (0:ℝ)..t,Real.exp (-k*u)*G u) ≤ E 0 := by
  let g := fun u : ℝ => Real.exp (-k*u)*G u
  let F := fun r => Real.exp (-k*r)*E r + ∫ u in (0:ℝ)..r,g u
  have hg : Continuous g := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul G.continuous
  have H (r : ℝ) (hr : r ∈ Icc 0 T) :
      HasDerivAt F (Real.exp (-k*r)*(D r+G r-k*E r)) r := by
    have H₁ := (((hasDerivAt_id r).const_mul (-k)).exp.mul (h r hr))
    have H₂ := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable (μ := volume) 0 r)
      (hg.stronglyMeasurableAtFilter volume _) hg.continuousAt
    change HasDerivAt ((fun x : ℝ => Real.exp (-k*id x)) * E + fun u => ∫ x in (0:ℝ)..u,g x) _ r
    convert H₁.add H₂ using 1
    dsimp only [g,id_eq]; ring
  have ham := antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    (fun r hr => (H r hr).continuousAt.continuousWithinAt)
    (fun r hr => (H r (interior_subset hr)).differentiableAt.differentiableWithinAt)
    (fun r hr => by rw [(H r (interior_subset hr)).deriv]
                    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hineq r (interior_subset hr))))
  simpa [F,g] using ham (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩) ht ht.1

end KS.Stability