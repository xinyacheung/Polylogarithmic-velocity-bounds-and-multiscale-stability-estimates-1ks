import KS.Stability.Localization.HeightAverageSpace
import KS.Stability.Localization.HeightPhysicalOscillation
open Set MeasureTheory Filter
open scoped Topology
namespace KS.Stability
/-- Fixed temperature Gibbs weights converge at each physical point,
with one upper bound valid at every test approximation index. -/
theorem local_physical_gibbs_weights (φ : ℕ→H1) (realφ : ∀ n,star (h1ToL2 (φ n))=h1ToL2 (φ n))
    (p epoch x₀ r L s : ℕ→ℝ) (a b M O P τ : ℝ) (tp : 0<τ)
    (lp : ∀ n,0<L n) (pos : ∀ n t,t∈Icc a b → 0<epoch n+(r n)^4*(L n*t))
    (k : ℕ→ℝ→ℝ) (π : ℕ→Measure ℝ) [∀ n,IsProbabilityMeasure (π n)]
    (sp : ∀ n,0<s n) (ss : ∀ n,2*s n≤1/8) (sn : Tendsto s atTop (𝓝 0))
    (supp : ∀ n,Function.support (k n)⊆Ioo (s n) (2*s n)) (ps : ∀ n,∀ᵐ h ∂π n,h∈Ioo (s n) (2*s n))
    (den : ∀ n,∀ f : ℝ→ℝ,(∫ h,f h ∂π n)=∫ h,k n h*f h)
    (F ψ : ℝ×ℝ→ℝ) :
    let U := fun n => finiteProtectedHLSlowVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let H := fun n => finiteProtectedHLSlowHeight (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let S := fun n (z : ℝ×ℝ) => (∫ h,H n z.1 (z.2+h) ∂π n)-H n a 0
    let R := Icc a b ×ˢ Icc (-(1/2):ℝ) (1/2)
    (∀ n t,t∈Icc a b → (∫ y in (-1:ℝ)..1,(U n t y)^2)≤M) →
    (∀ n,∀ z∈R,|H n z.1 z.2-H n a 0|≤O) → (∀ z∈R,ψ z≤P) →
    (∀ z∈R,Tendsto (fun n => H n z.1 z.2-H n a 0) atTop (𝓝 (F z))) →
    ∀ z∈R,(∀ n,Real.exp ((ψ z-S n z)/τ)≤Real.exp ((P+O+Real.sqrt M)/τ)) ∧
       Tendsto (fun n => Real.exp ((ψ z-S n z)/τ)) atTop (𝓝 (Real.exp ((ψ z-F z)/τ))) := by
  intro U H S R mass osc cap limit z hz
  let d := fun n => (∫ h,H n z.1 (z.2+h) ∂π n)-H n z.1 z.2
  have E (n : ℕ) : |d n|≤Real.sqrt (2*s n)*Real.sqrt M := by
    dsimp only [d]
    rw [local_kernel_probability_slice (k n) (π n) _ _ (sp n) (lt_of_le_of_lt (ss n) (by norm_num)) hz.2 (supp n) (den n)]
    exact local_height_average_space (k n) (π n) _ _ (sp n) (lt_of_le_of_lt (ss n) (by norm_num)) hz.2
      (supp n) (ps n) (den n) (φ n) (realφ n) _ _ _ _ _ _ (lp n) (pos n _ hz.1) M (mass n _ hz.1)
  have alg (n : ℕ) : S n z=d n+(H n z.1 z.2-H n a 0) := by dsimp only [S,d]; ring
  constructor
  · intro n
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ tp.le
    have root : Real.sqrt (2*s n)≤1 := (Real.sqrt_le_sqrt (le_trans (ss n) (by norm_num : (1/8:ℝ)≤1))).trans_eq (by simp)
    have fee := (E n).trans ((mul_le_mul_of_nonneg_right root (Real.sqrt_nonneg M)).trans_eq (one_mul _))
    rw [alg]
    linarith only [(abs_le.mp fee).1,(abs_le.mp (osc n z hz)).1,cap z hz]
  · have fee := ((sn.const_mul 2).sqrt).mul_const (Real.sqrt M)
    simp only [mul_zero,Real.sqrt_zero,zero_mul] at fee
    have dc : Tendsto d atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 (by simpa only [Real.norm_eq_abs] using squeeze_zero (fun n => abs_nonneg (d n)) E fee)
    have sc := dc.add (limit z hz)
    simp only [zero_add] at sc
    apply Real.continuous_exp.continuousAt.tendsto.comp
    simpa only [alg] using (tendsto_const_nhds.sub sc).div_const τ

end KS.Stability