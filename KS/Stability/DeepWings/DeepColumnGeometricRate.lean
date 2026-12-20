import KS.Stability.Estimates.AmplitudeMaterialBudget
import KS.Stability.PhysicalSpace.DeepGeometryPayment

open scoped BigOperators

namespace KS.Stability

/-- The receiving depth h V^(2-κ), after losing at most its half over
the true column, gives the current material rate in exactly the same
physical amplitude. -/
theorem deepColumn_geometric_rate {h V κ a G : ℝ} (hh : 0 < h) (hV : 0 < V)
    (hG : (h*V^(2-κ)/2)^2/(8*h^2*V^2) ≤ G) :
    V^(4/3-a-2*κ)/64 ≤ (V^(-2/3-a)/2)*G := by
  have E : (V^(2-κ))^2 = V^(2-2*κ)*V^2 := by
    rw [pow_two,← Real.rpow_add hV,← Real.rpow_natCast V 2,← Real.rpow_add hV]
    congr 1
    ring
  have hE : (h*V^(2-κ)/2)^2/(8*h^2*V^2) = V^(2-2*κ)/32 := by
    rw [div_pow,mul_pow,E]
    field_simp [hh.ne',hV.ne']
    ring
  rw [hE] at hG
  calc
    _ = (V^(-2/3-a)/2)*(V^(2-2*κ)/32) := by
      calc
        _ = (V^(-2/3-a)*V^(2-2*κ))/64 := by rw [← Real.rpow_add hV]; congr 2; ring
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hG (by positivity)

/-- The current term is counted once inside the true sum of layer
geometry. Other nonnegative layers remain in that sum. -/
theorem deepColumn_layer_geometric_rate {ι : Type*} (I : Finset ι) (i : ι) (hi : i ∈ I)
    (θ G : ι → ℝ) (hθ : ∀ j ∈ I, 0 ≤ θ j) (hGt : ∀ j ∈ I, 0 ≤ G j)
    {h V κ a : ℝ} (hh : 0 < h) (hV : 0 < V) (hθi : θ i = V^(-2/3-a))
    (hGi : (h*V^(2-κ)/2)^2/(8*h^2*V^2) ≤ G i) :
    V^(4/3-a-2*κ)/64 ≤ (∑ j ∈ I,θ j*G j)/2 := by
  have H := deepColumn_geometric_rate (a := a) hh hV hGi
  rw [← hθi] at H
  have Hs := Finset.single_le_sum (f := fun j => θ j*G j)
    (fun j hj => mul_nonneg (hθ j hj) (hGt j hj)) hi
  calc
    _ ≤ θ i/2*G i := H
    _ = θ i*G i/2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right Hs (by norm_num)


end KS.Stability
