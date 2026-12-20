import KS.Stability.Estimates.StoppedActualAllFeet
import KS.Stability.Reverse.SignedPressureIntegralSplit
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Upper bound for the signed foot column after fixing the true all-layer
constant Θ. No absolute value is taken on the common linear forcing. -/
theorem reverse_signed_foot_integral {a g : ℝ} (ha : 0<a) (hg : 0<g ∧ g<1) :
    ∃ C m : ℝ,1≤C ∧ 1<m ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ)
      (t l w K : ℝ) (Y : ℝ → ℝ),
      let F := fun x => ∑ i,(j i).θ/2*(j i).observedFootError 0 0 (t,x)
      let V := scaleAmplitude V₀ g n
      0<t → (∀ i,t∈Icc (j i).a (j i).b) → MemLp Y 2 volume → (∀ x,x∉Icc l (l+w) → Y x=0) →
      1≤V₀ → m≤V → (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
      (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
      (∀ x∈Icc l (l+w),∀ i,∃ pl pr,
        let u := x-(j i).speed*(t-(j i).epoch)
        ProtectedActualFootPast φ hφ pl t ((j i).finiteLeft t u+(j i).speed*(t-(j i).epoch)) K ∧
        ProtectedActualFootPast φ hφ pr t ((j i).finiteRight t u+(j i).speed*(t-(j i).epoch)) K) →
      (∫ x,F x*(Y x)^2)≤(C*K^2*V^(-2/3-a))*(∫ x,(Y x)^2) := by
  obtain ⟨C,m,hC,hm,M⟩ := stopped_actual_all_feet ha hg
  refine ⟨C,m,hC,hm,?_⟩
  intro V₀ n φ hφ j t l w K Y F V ht htI hY off h0 hV θcap cap feet
  have I := (reverse_signed_pressure_integral_split j t l w K ht htI Y hY off feet).1
  let k := C*K^2*V^(-2/3-a)
  rw [←integral_const_mul]
  apply integral_mono I (hY.integrable_sq.const_mul k)
  intro x
  by_cases hx : x∈Icc l (l+w)
  · let e := physicalKSHeightLinearTerm φ hφ t x
    have H := M V₀ n φ hφ j 0 0 t x K 1 h0 hV θcap cap (by
      simpa only [zero_mul,add_zero] using feet x hx)
    simp only [one_pow,mul_one,zero_mul,add_zero] at H
    have row : (∑ i,(j i).θ/2*((j i).observedFootError 0 0 (t,x)-e))=
        F x-(∑ i,(j i).θ)*e/2 := by
      simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.sum_div]
      dsimp only [F]
      ring
    change (∑ i,(j i).θ/2*((j i).observedFootError 0 0 (t,x)-e))≤-(∑ i,(j i).θ)*e/2+k at H
    rw [row] at H
    exact mul_le_mul_of_nonneg_right (by linarith only [H] : F x≤k) (sq_nonneg _)
  · simp [off x hx]

end KS.Stability
