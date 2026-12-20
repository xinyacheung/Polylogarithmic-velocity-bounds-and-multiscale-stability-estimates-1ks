import KS.Stability.Localization.RayResidualMass
import KS.Stability.Localization.HeightSpaceMass
import KS.Stability.FiniteIntervals.HLRayAverage
import KS.Stability.FiniteIntervals.HLTrueRaySegment
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Moving comparison for the actual height under a slice L² cap.
The ray and radius can be chosen independently of the solution. -/
theorem local_height_physical_ray_upper :
    ∃ C₁ C₃ : ℝ,0≤C₁ ∧ 0≤C₃ ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p s x₀ r L a t₀ t₁ y v δ M : ℝ),0<L → a<t₀ → t₀≤t₁ → 0<s+r^4*(L*a) → 0<δ →
    let c := fun t => y+v*(t-t₀)
    let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L
    let H := finiteProtectedHLSlowHeight φ hφ p s x₀ r L
    (∀ t∈Icc t₀ t₁,-1≤c t-δ ∧ c t+δ≤1) →
    (∀ t∈Icc t₀ t₁,(∫ x in (-1:ℝ)..1,(U t x)^2)≤M) →
    H t₁ (c t₁)-H t₀ y ≤ (t₁-t₀)*(v^2/2)+2*Real.sqrt δ*Real.sqrt M+
      (t₁-t₀)*((L^3)⁻¹*(C₃*(2+δ⁻¹*M)/δ^3)+(r^2/L)*(C₁*(2+δ⁻¹*M)/δ)) := by
  obtain ⟨C₁,C₃,p₁,p₃,rule⟩ := local_ray_residual_mass
  refine ⟨C₁,C₃,p₁,p₃,?_⟩
  intro φ hφ p s x₀ r L a t₀ t₁ y v δ M hL aa tt hs hd c U H box mass
  let pair := fun z : ℝ × ℝ => (s+r^4*(L*z.1),x₀+r*(L*(c z.1+δ*z.2))+p*((s+r^4*(L*z.1))-s))
  let e := fun t z => r^6*physicalKSHeightLinearTerm φ hφ (pair (t,z)).1 (pair (t,z)).2
  have pos (t : ℝ) (ht : t∈Icc t₀ t₁) : 0<s+r^4*(L*t) := by
    apply hs.trans_le; gcongr; exact aa.le.trans ht.1
  have cp : Continuous pair := by dsimp [pair,c]; fun_prop
  have ce : ContinuousOn (Function.uncurry e) (Icc t₀ t₁ ×ˢ Icc (-1:ℝ) 1) :=
    (continuousOn_const (c := r^6)).mul ((physicalKSHeightLinearTerm_continuousOn_positive φ hφ).comp (f := pair) cp.continuousOn
      (fun z hz => ⟨pos z.1 hz.1,mem_univ _⟩))
  apply ray_average tt e ce _ (fun t ht => rule φ hφ p s x₀ r L t (c t) δ M hL (pos t ht) hd (box t ht).1 (box t ht).2 (mass t ht))
  intro z hz
  have path (t : ℝ) : y+δ*z+v*(t-t₀)=c t+δ*z := by dsimp [c]; ring
  have R := finite_HL_ray_segment φ hφ p s x₀ r L a t₀ t₁ (y+δ*z) v hL aa tt hs
  dsimp only at R
  simp only [path] at R
  change H t₁ (c t₁+δ*z)-H t₀ (y+δ*z)≤(t₁-t₀)*(v^2/2)+∫ t in t₀..t₁,e t z at R
  have E (t : ℝ) (ht : t∈Icc t₀ t₁) :
      |H t (c t+δ*z)-H t (c t)|≤Real.sqrt δ*Real.sqrt M := by
    obtain ⟨l,h⟩ := box t ht
    have V : |δ*z|≤δ := by rw [abs_mul,abs_of_pos hd]; simpa using mul_le_mul_of_nonneg_left (abs_le.mpr hz) hd.le
    have P := abs_le.mp V
    have A := local_height_space_mass φ hφ p s x₀ r L t hL (pos t ht) (c t+δ*z)
      ⟨by linarith only [l,P.1],by linarith only [h,P.2]⟩ (c t) ⟨by linarith only [l,hd],by linarith only [h,hd]⟩
    rw [add_sub_cancel_left] at A
    exact A.trans (mul_le_mul (Real.sqrt_le_sqrt V) (Real.sqrt_le_sqrt (mass t ht)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have A := (le_abs_self _).trans (E t₀ ⟨le_rfl,tt⟩)
  have B := (neg_le_abs _).trans (E t₁ ⟨tt,le_rfl⟩)
  simp only [c,sub_self,mul_zero,add_zero] at A
  linarith only [A,B,R]
end KS.Stability