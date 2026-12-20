import KS.Stability.PhysicalSpace.ActualFiniteMaterialAbsorption
import KS.Stability.Estimates.AmplitudeMaterialBudget
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators
namespace KS.Stability
/-- The choice of threshold precedes the root amplitude, the number of
actual observed layers and the physical test. -/
theorem stopped_observed_material_payment (C₄ C₂ a g : ℝ)
    (h4 : 0≤C₄) (h2 : 0≤C₂) (ha : 0<a) (hg : 0<g ∧ g<1) :
    ∃ m : ℝ,1<m ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : ℕ → PhysicalFiniteHeightLayer φ hφ) (p s₀ t c d x k z : ℝ)
      (_h0 : 1≤V₀) (_hn : m≤scaleAmplitude V₀ g n) (_hk : 0≤k) (_hkV : k≤(scaleAmplitude V₀ g n)^(1/3 : ℝ))
      (_hθ : ∀ i≤n,(j i).θ=(scaleAmplitude V₀ g i)^(-(2/3+a)))
      (_hL : ∀ i≤n,((j i).L : ℝ)≤scaleAmplitude V₀ g i)
      (_ht : 0<t) (_htI : ∀ i≤n,t ∈ Icc (j i).a (j i).b)
      (_hBuf : ∀ i≤n,∀ y ∈ Icc c d,y+p*(t-s₀)-(j i).speed*(t-(j i).epoch) ∈
        Ioo ((j i).u+4*(j i).age*((j i).L : ℝ)) ((j i).v-4*(j i).age*((j i).L : ℝ)))
      (_hx : x ∈ Icc c d),
      let A := deriv (fun y => ∑ i : Fin (n+1),(j i.val).observe p s₀ y t) x
      let D := ∑ i : Fin (n+1),(j i.val).θ*(deriv ((j i.val).bareObservation p s₀ t) x)^2
      let G := ∑ i : Fin (n+1),(j i.val).θ/2*((j i.val).observedGeometry p s₀ t x)
      (-(D/4)-G+(C₄*A^4+C₂*k^2*A^2))*z^2≤ (-(D/8)-G)*z^2 := by
  obtain ⟨m,hm,H⟩ := scaleAmplitude_material_joint_absorption (C := 2) h4 h2 ha hg
  refine ⟨m,hm,?_⟩
  intro V₀ n φ hφ j p s₀ t c d x k z h0 hn hk hkV hθ hL ht htI hBuf hx A D G
  let v := scaleAmplitude V₀ g
  let q := fun i : ℕ => deriv ((j i).bareObservation p s₀ t) x
  let θ := fun i : ℕ => (v i)^(-(2/3+a))
  have hs := physicalFiniteObservedLayers_material_slope (fun i : Fin (n+1) => j i.val) p s₀ t c d x ht
    (fun i => htI i.val (Nat.le_of_lt_succ i.isLt))
    (fun i => hBuf i.val (Nat.le_of_lt_succ i.isLt)) hx
  have hw (i : Fin (n+1)) : (j i.val).θ=θ i.val := hθ i.val (Nat.le_of_lt_succ i.isLt)
  have heA : A=(∑ i ∈ Finset.range (n+1),θ i*q i)/2 := by
    change deriv _ x=_
    rw [hs]
    simp only [hw]
    rw [← Fin.sum_univ_eq_sum_range]
  have heD : D=∑ i ∈ Finset.range (n+1),θ i*(q i)^2 := by
    dsimp only [D]
    simp only [hw]
    rw [← Fin.sum_univ_eq_sum_range]
  have hq (i : ℕ) (hi : i≤n) : |q i|≤2*v i :=
    ((j i).bareObservation_deriv_bound p s₀ t x).trans (mul_le_mul_of_nonneg_left (hL i hi) (by norm_num))
  rw [heA,heD]
  exact mul_le_mul_of_nonneg_right (H V₀ n q k G h0 hn hq hk hkV) (sq_nonneg z)
end KS.Stability
