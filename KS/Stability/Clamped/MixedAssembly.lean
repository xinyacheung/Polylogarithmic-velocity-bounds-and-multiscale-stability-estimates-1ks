import KS.Stability.Clamped.PhysicalSections
open Set MeasureTheory
open scoped NNReal ContDiff
namespace KS.Stability
variable {n : ℕ}

theorem clamped_mixed_double_sum (w c : Fin n → ℝ) (P : Fin n → Fin n → ℝ → ℝ)
    (hP : ∀ i j, Continuous (P i j)) :
    (∑ i, w i * ∑ j, (∫ y in (0:ℝ)..1,P i j y)*c j) =
    ∫ y in (0:ℝ)..1, ∑ i, ∑ j, w i*c j*P i j y := by
  let G := fun i j y => w i*c j*P i j y
  have hc (i j : Fin n) : Continuous (G i j) := continuous_const.mul (hP i j)
  have he (i : Fin n) := intervalIntegral.integral_finsetSum (a := (0:ℝ)) (b := 1) (μ := volume)
    (s := Finset.univ) (f := G i) (fun j _ => (hc i j).intervalIntegrable ..)
  have ho := intervalIntegral.integral_finsetSum (a := (0:ℝ)) (b := 1) (μ := volume)
    (s := Finset.univ) (f := fun i y => ∑ j, G i j y)
    (fun i _ => (continuous_finsetSum _ (fun j _ => hc i j)).intervalIntegrable ..)
  change _ = ∫ y in (0:ℝ)..1, ∑ i, ∑ j, G i j y
  rw [ho]
  apply Finset.sum_congr rfl
  intro i _
  rw [he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [G]; rw [intervalIntegral.integral_const_mul]; ring

/-- At each spatial point summation of all matrix entries reconstructs the
four terms of the clamped weak operator acting on the actual finite field. -/
theorem clamped_mixed_density (a b k : ℝ) (w c f g h : Fin n → ℝ) :
    (∑ i, ∑ j, w i*c j*(-a^2*h j*h i + a*g j*g i + (b*g j+k*f j)*f i)) =
    -a^2*(∑ i,c i*h i)*(∑ i,w i*h i) + a*(∑ i,c i*g i)*(∑ i,w i*g i) +
      (b*(∑ i,c i*g i)+k*(∑ i,c i*f i))*(∑ i,w i*f i) := by
  let F := ∑ i,c i*f i
  let G := ∑ i,c i*g i
  let H := ∑ i,c i*h i
  have eq (i : Fin n) :
      (∑ j, w i*c j*(-a^2*h j*h i + a*g j*g i + (b*g j+k*f j)*f i)) =
      (-a^2*H)*(w i*h i)+(a*G)*(w i*g i)+(b*G+k*F)*(w i*f i) := by
    dsimp only [H,G,F]
    simp only [add_mul,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intros; ring
  simp_rw [eq]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  change (-a^2*H)*(∑ i,w i*h i)+(a*G)*(∑ i,w i*g i)+(b*G+k*F)*(∑ i,w i*f i) = _
  rfl

end KS.Stability