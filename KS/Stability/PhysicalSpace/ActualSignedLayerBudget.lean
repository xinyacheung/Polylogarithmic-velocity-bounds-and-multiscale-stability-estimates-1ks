import KS.Stability.Estimates.FootCostIntegrals
import KS.Stability.PhysicalSpace.ActualDensityIntegrable
import KS.Stability.Estimates.SignedIntegralSplit
import KS.Stability.Estimates.AbsorbedSpatialBudget

open Set Filter MeasureTheory
open scoped ENNReal BigOperators

namespace KS.Stability

/-- Slice estimate for the actual signed coefficient tuple used in the
unmollified energy. Compression is counted once and geometry survives on the left. -/
theorem actual_signed_layer_budget {k : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ V E : Fin k → ℝ)
    (hh : ∀ j, 0 < h j) (hθ : ∀ j, 0 ≤ θ j) (hV : ∀ j, 0 ≤ V j)
    {a c t : ℝ} (ha : 0 < a) (hac : a ≤ c) (ht : t ∈ Icc a c)
    (P : H1) (Z : H2) (hZ : h2ToL2 Z = h1D1 P) (C Q : ℝ)
    (hq : ∀ x, |deriv (physicalKSHeightSlope φ hφ t) x| ≤ Q)
    (hd : ∀ j x, |deriv (physicalKSHeightGap φ hφ (h j) t) x| ≤ C*V j)
    (hE : ∀ j x, ∀ y ∈ Icc (physicalKSLeftFoot φ hφ (h j) hac (t,x))
      (physicalKSRightFoot φ hφ (h j) hac (t,x)), |physicalKSHeightLinearTerm φ hφ t y| ≤ E j)
    (hbudget : 513*C^2*(∑ j, θ j*V j^(2/3 : ℝ))^3 ≤ 2) :
    let F := physicalLayerWeakJetCoefficients φ hφ h θ hac
    let B := fun x => ∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) t x
    let W := fun x => (h1Representative P x).re
    let Y := fun x => Real.exp (-B x)*W x
    let J := fun x => linearizedHeightWeakJetDensity (F.1 (t,x)) (F.2.1 (t,x)) (F.2.2.1 (t,x))
      (F.2.2.2 (t,x)) (W x) (h2Representative0 Z x).re (h2Representative1 Z x).re
    let S := fun x => ∑ j, θ j*(deriv (physicalKSHeightGap φ hφ (h j) t) x)^2
    let G := fun x => ∑ j, θ j*physicalKSFootGeometry φ hφ (h j) hac (t,x)
    let z := (∑ j, θ j)*Q
    Integrable J ∧ (∫ x, J x)+(∫ x, (deriv (deriv Y) x)^2)/4+
      (∫ x, S x*(Y x)^2)/8+(∫ x, G x*(Y x)^2)/2 ≤
      (∫ x, deriv (physicalKSHeightSlope φ hφ t) x*(Y x)^2)/2+
      (4+(1+65*z^2)/4+17*(z^2+(∑ j, θ j/h j)^2)+(∑ j, θ j*E j)/2)*(∫ x, (Y x)^2) := by
  let F := physicalLayerWeakJetCoefficients φ hφ h θ hac
  let B := fun x => ∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) t x
  let W := fun x => (h1Representative P x).re
  let Y := fun x => Real.exp (-B x)*W x
  let J := fun x => linearizedHeightWeakJetDensity (F.1 (t,x)) (F.2.1 (t,x)) (F.2.2.1 (t,x))
      (F.2.2.2 (t,x)) (W x) (h2Representative0 Z x).re (h2Representative1 Z x).re
  let U := physicalKSHeightSlope φ hφ t
  let e := physicalKSHeightLinearTerm φ hφ t
  let d := fun j => deriv (physicalKSHeightGap φ hφ (h j) t)
  let S := fun x => ∑ j, θ j*(d j x)^2
  let err := fun x => ∑ j, θ j*physicalKSFootError φ hφ (h j) hac (t,x)
  let G := fun x => ∑ j, θ j*physicalKSFootGeometry φ hφ (h j) hac (t,x)
  have ht₀ := ha.trans_le ht.1
  obtain ⟨_,_,_,_,hy,_,_,_,_,_,_⟩ := conjugated_actual_regularity φ hφ h θ hh ht₀ P Z hZ
  have hs := (memLp_two_iff_integrable_sq hy.aestronglyMeasurable).mp hy
  have hI (f : ℝ → ℝ) (hf : MemLp f ∞ volume) : Integrable (fun x => f x*(Y x)^2) :=
    memLp_one_iff_integrable.mp (hf.fun_mul (memLp_one_iff_integrable.mpr hs))
  obtain ⟨hqb,_,hqb₂⟩ := physical_pressure_memLp φ hφ ht₀
  obtain ⟨_,he⟩ := physical_linear_pressure φ hφ ht₀
  have heb : MemLp e ∞ volume := by
    have H := hqb₂.neg.sub hqb
    apply H.ae_eq
    exact Eventually.of_forall fun x => (he x).symm
  have hSm : Measurable S := Finset.measurable_fun_sum _ fun j _ =>
    measurable_const.mul ((measurable_deriv _).pow_const 2)
  have hSb : MemLp S ∞ volume := by
    apply memLp_top_of_bound hSm.aestronglyMeasurable (∑ j, θ j*(C*V j)^2)
    apply Eventually.of_forall
    intro x
    have hn : 0 ≤ S x := Finset.sum_nonneg fun j _ => mul_nonneg (hθ j) (sq_nonneg _)
    rw [Real.norm_of_nonneg hn]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd j x) 2) (hθ j)
  obtain ⟨hG,herr,_,hcost⟩ := foot_cost_integrals φ hφ h θ E hh hθ ha hac ht hE Y hy
  have Hj := actual_density_integrable φ hφ h θ hh ht₀ P Z hZ
  obtain ⟨hJ,Hsplit⟩ := signed_integral_split J _ (deriv U) e err G S (fun x => (Y x)^2)
    (∑ j, θ j) Hj (hI _ hqb) (hI _ heb) herr hG (hI _ hSb)
    (actual_material_split φ hφ h θ hh ha hac ht P Z)
  have H := absorbed_spatial_budget φ hφ h θ V hh hθ hV ht₀ P Z hZ C Q hq hd hbudget
  refine ⟨hJ,?_⟩
  dsimp only at H ⊢
  linarith only [H,Hsplit,hcost]

end KS.Stability
