import KS.Stability.Estimates.ClippedEnvelopeGeometryField
import KS.Stability.Estimates.LayeredMaterial
import KS.Stability.Estimates.HeightWeightUniformTime
import KS.Stability.FiniteIntervals.ObserverActualTimeTrace

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- Coordinate clipping does not impair the actual time modulus of a
height slice or of its attained finite envelope. -/
theorem finiteClippedEnvelopeGap_time_lipschitz (H : ℝ → ℝ → ℝ)
    {a b u v h x : ℝ} {K L : NNReal} (hab : a ≤ b) (huv : u ≤ v) (hh : 0 < h)
    (hT : ∀ y ∈ Icc u v, LipschitzOnWith K (fun t => H t y) (Icc a b))
    (hX : ∀ t ∈ Icc a b, ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, |H t x-H t y| ≤ (L : ℝ)*|x-y|) :
    LipschitzWith (K+K) (fun t => finiteClippedEnvelopeGap H hab huv h (t,x)) := by
  let G := fun t x => H (projIcc a b hab t) (projIcc u v huv x)
  let C := fun t => twoFootEnvelope (G t) h x
  have hGL (t x y : ℝ) : |G t x-G t y| ≤ (L : ℝ)*|x-y| :=
    clipped_height_lipschitz huv L.coe_nonneg (hX _ (projIcc a b hab t).property) x y
  have hGT (y : ℝ) : LipschitzWith K (fun t => G t y) := by
    apply LipschitzWith.of_dist_le_mul
    intro t s
    have H := (LipschitzWith.projIcc hab).dist_le_mul t s
    simp only [NNReal.coe_one,one_mul,Subtype.dist_eq] at H
    exact ((hT _ (projIcc u v huv y).property).dist_le_mul _ (projIcc a b hab t).property
      _ (projIcc a b hab s).property).trans (mul_le_mul_of_nonneg_left H K.coe_nonneg)
  have hc : LipschitzWith K C := by
    rw [← lipschitzOnWith_univ]
    exact twoFootEnvelope_lipschitzOn_time hh (fun t _ => hGL t) (fun y _ => (hGT y).lipschitzOnWith)
  apply LipschitzWith.of_dist_le_mul
  intro t s
  have H := (hGT x).dist_le_mul t s
  have J := hc.dist_le_mul t s
  rw [Real.dist_eq] at H J ⊢
  change |(G t x-C t)-(G s x-C s)| ≤ ↑(K+K)*|t-s|
  rw [show (G t x-C t)-(G s x-C s) = (G t x-G s x)-(C t-C s) by ring,NNReal.coe_add,add_mul]
  exact (abs_sub _ _).trans (add_le_add H J)

/-- The time cutoff of the actual finite observation is the sum of
the original ancestor height weights and the same new finite gap. -/
noncomputable def finiteLayeredObservation {n : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ : Fin n → ℝ)
    {a b u v : ℝ} (hab : a ≤ b) (huv : u ≤ v) (h₀ θ₀ t x : ℝ) : ℝ :=
  (∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) t x)+
    θ₀*finiteClippedEnvelopeGap (physicalKSHeight φ hφ) hab huv h₀ (t,x)/2

theorem finiteLayeredObservation_time_lipschitz {n : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ : Fin n → ℝ) (hh : ∀ j, 0 < h j)
    {a b u v h₀ θ₀ : ℝ} {K L : NNReal} (hab : a ≤ b) (huv : u ≤ v)
    (ha : 0 < a) (hh₀ : 0 < h₀)
    (hT : ∀ y ∈ Icc u v, LipschitzOnWith K (fun t => physicalKSHeight φ hφ t y) (Icc a b))
    (hX : ∀ t ∈ Icc a b, ∀ x ∈ Icc u v, ∀ y ∈ Icc u v,
      |physicalKSHeight φ hφ t x-physicalKSHeight φ hφ t y| ≤ (L : ℝ)*|x-y|) :
    ∃ C : NNReal, ∀ x, LipschitzOnWith C
      (fun t => finiteLayeredObservation φ hφ h θ hab huv h₀ θ₀ t x) (Icc a b) := by
  have HC (j : Fin n) := physicalKSHeightGap_uniform_time_lipschitz φ hφ (hh j) ha hab
  choose D hD using HC
  let C : NNReal := ⟨(∑ j : Fin n, |θ j/2| * (D j : ℝ))+|θ₀/2| * (↑K+↑K),by positivity⟩
  refine ⟨C,?_⟩
  intro x
  have hL₀ := finiteClippedEnvelopeGap_time_lipschitz (x := x) (physicalKSHeight φ hφ)
    hab huv hh₀ hT hX
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht σ hσ
  let Δ := fun τ => finiteClippedEnvelopeGap (physicalKSHeight φ hφ) hab huv h₀ (τ,x)
  let F := fun j τ => physicalKSHeightWeight φ hφ (h j) (θ j) τ x
  have hf (j : Fin n) : |F j t-F j σ| ≤ (|θ j/2| * (D j : ℝ))*|t-σ| := by
    have H := (hD j x).dist_le_mul t ht σ hσ
    rw [Real.dist_eq,Real.dist_eq] at H
    change |(θ j/2)*physicalKSHeightGap φ hφ (h j) t x-(θ j/2)*physicalKSHeightGap φ hφ (h j) σ x| ≤ _
    rw [←mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left H (abs_nonneg _)
  have hd : |(θ₀*Δ t/2)-(θ₀*Δ σ/2)| ≤ |θ₀/2| * (↑K+↑K)*|t-σ| := by
    have H := hL₀.dist_le_mul t σ
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_add] at H
    change |Δ t-Δ σ| ≤ _ at H
    rw [show θ₀*Δ t/2-θ₀*Δ σ/2=(θ₀/2)*(Δ t-Δ σ) by ring,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left H (abs_nonneg _)
  rw [Real.dist_eq,Real.dist_eq]
  change |((∑ j,F j t)+θ₀*Δ t/2)-((∑ j,F j σ)+θ₀*Δ σ/2)| ≤ _
  rw [show ((∑ j,F j t)+θ₀*Δ t/2)-((∑ j,F j σ)+θ₀*Δ σ/2)=
    (∑ j,(F j t-F j σ))+(θ₀*Δ t/2-θ₀*Δ σ/2) by rw [Finset.sum_sub_distrib]; ring]
  refine (abs_add_le _ _).trans ((add_le_add (Finset.abs_sum_le_sum_abs _ _) hd).trans ?_)
  have H := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hf j)
  rw [← Finset.sum_mul] at H
  exact (add_le_add H le_rfl).trans_eq (by
    change (∑ j,(|θ j/2| * (D j : ℝ)))*|t-σ|+|θ₀/2| * ((K : ℝ)+(K : ℝ))*|t-σ| =
      ((∑ j,(|θ j/2| * (D j : ℝ)))+|θ₀/2| * ((K : ℝ)+(K : ℝ)))*|t-σ|
    ring)


end KS.Stability
