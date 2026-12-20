import KS.Stability.Clamped.PhysicalSections
open Set MeasureTheory
open scoped NNReal ContDiff
namespace KS.Stability
variable {n : ℕ}

theorem clamped_double_sum (c : Fin n → ℝ) (P : Fin n → Fin n → ℝ → ℝ)
    (hP : ∀ i j, Continuous (P i j)) :
    (∑ i, c i * ∑ j, (∫ y in (0:ℝ)..1,P i j y)*c j) =
    ∫ y in (0:ℝ)..1, ∑ i, ∑ j, c i*c j*P i j y := by
  let G := fun i j y => c i*c j*P i j y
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
theorem clamped_sum_density (a b k : ℝ) (c f g h : Fin n → ℝ) :
    (∑ i, ∑ j, c i*c j*(-a^2*h j*h i + a*g j*g i + (b*g j+k*f j)*f i)) =
    -a^2*(∑ i,c i*h i)^2 + a*(∑ i,c i*g i)^2 +
      (b*(∑ i,c i*g i)+k*(∑ i,c i*f i))*(∑ i,c i*f i) := by
  let F := ∑ i,c i*f i
  let G := ∑ i,c i*g i
  let H := ∑ i,c i*h i
  have eq (i : Fin n) :
      (∑ j, c i*c j*(-a^2*h j*h i + a*g j*g i + (b*g j+k*f j)*f i)) =
      (-a^2*H)*(c i*h i)+(a*G)*(c i*g i)+(b*G+k*F)*(c i*f i) := by
    dsimp only [H,G,F]
    simp only [add_mul,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intros; ring
  simp_rw [eq]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  change (-a^2*H)*H+(a*G)*G+(b*G+k*F)*F = -a^2*H^2+a*G^2+(b*G+k*F)*F
  ring

end KS.Stability