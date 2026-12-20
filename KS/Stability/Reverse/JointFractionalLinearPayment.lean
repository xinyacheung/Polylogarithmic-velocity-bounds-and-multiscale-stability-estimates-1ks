import KS.Stability.DeepWings.DeepLinearCost
import KS.Stability.Estimates.SupportedActualPressure
import KS.Stability.Estimates.ProtectedStoppedMeasuredDeep
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal
namespace KS.Stability
theorem reverse_joint_fractional_linear_payment {a g κ σ : ℝ} (ha : 0<a) (hg : 0<g ∧ g<1)
    (hκ : 2*κ<a) (hE : 0<4/3-a-2*κ) (sp : 0<σ) (s₁ : σ≤1) :
    ∃ m : ℝ,1<m ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) (t : ℝ) (Y : ℝ → ℝ),
      let V := scaleAmplitude V₀ g n
      let Θ := ∑ i,(j i).θ
      0<t → 1≤V₀ → m≤V → (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
      (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
      (∀ᵐ x ∂volume,(Y x≠0 ∨ deriv Y x≠0) → ∃ p,ProtectedActualFootPast φ hφ p t x V) →
      Differentiable ℝ Y → (∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv Y) x) →
      (∀ u v,AbsolutelyContinuousOnInterval Y u v) → (∀ u v,AbsolutelyContinuousOnInterval (deriv Y) u v) →
      MemLp Y 2 volume → MemLp (deriv Y) 2 volume → MemLp (deriv (deriv Y)) 2 volume →
      -(Θ/2)*(∫ x,physicalKSHeightLinearTerm φ hφ t x*(Y x)^2)≤(σ/16)*(∫ x,(deriv (deriv Y) x)^2)+
        (V^(4/3-a-2*κ)/256)*(∫ x,(Y x)^2) := by
  obtain ⟨B,hB,H⟩ := physicalKS_four_local_jets_of_amplitude_protected_past
  obtain ⟨m,hm,S⟩ := stopped_deep_curvature_budget ha hg
  let B' := B/σ
  have Bp : 1≤B' := (le_div_iff₀ sp).2 (by simpa only [one_mul] using s₁.trans hB)
  obtain ⟨m',_,cost⟩ := deep_linear_cost Bp hκ hE
  refine ⟨max m m',hm.trans_le (le_max_left _ _),?_⟩
  intro V₀ n φ hφ j t Y V Θ ht h0 hV hθ hL hp hY hD hA hA' hN hN' hN''
  have hmV := (le_max_left m m').trans hV
  have cap : ∀ᵐ x ∂volume,(Y x≠0 ∨ deriv Y x≠0) → |Θ*deriv (physicalKSHeightSlope φ hφ t) x|≤2*B*V^(2/3-a) := by
    filter_upwards [hp] with x hx
    intro active
    obtain ⟨p,hV1,hPast,hAmp⟩ := hx active
    have K := H φ hφ p t x V hV1 hPast hAmp 1 (by norm_num)
    simp only [iteratedDeriv_one,Nat.cast_one,show (1+(1:ℝ)/3)=4/3 by norm_num] at K
    have vp : 0<V := zero_lt_one.trans_le hV1
    have pre := scaleAmplitude_prefix_ge h0 hg hmV
    have ts : 0≤Θ := Finset.sum_nonneg (fun i _ => by
      rw [hθ]
      exact Real.rpow_nonneg ((zero_lt_one.trans hm).le.trans (pre i.val (Nat.le_of_lt_succ i.isLt))) _)
    rw [abs_mul,abs_of_nonneg ts]
    have z := mul_le_mul (S V₀ n φ hφ j h0 hmV hθ hL).1 K (abs_nonneg _) (by positivity)
    have he : V^(-2/3-a)*V^(4/3:ℝ)=V^(2/3-a) := by rw [←Real.rpow_add vp]; congr 1; ring
    change Θ*|deriv (physicalKSHeightSlope φ hφ t) x|≤(2*V^(-2/3-a))*(B*V^(4/3:ℝ)) at z
    exact z.trans_eq (by calc
      _ = 2*B*(V^(-2/3-a)*V^(4/3:ℝ)) := by ring
      _ = _ := by rw [he])
  have scaled : ∀ᵐ x ∂volume,(Y x≠0 ∨ deriv Y x≠0) → |(Θ/σ)*deriv (physicalKSHeightSlope φ hφ t) x|≤2*B'*V^(2/3-a) := by
    filter_upwards [cap] with x hx
    intro hy
    rw [div_mul_eq_mul_div,abs_div,abs_of_pos sp]
    exact (div_le_div_of_nonneg_right (hx hy) sp.le).trans_eq (by dsimp only [B']; ring)
  have pay := supported_actual_pressure φ hφ ht (Θ/σ) _ Y scaled hY hD hA hA' hN hN' hN''
  have z := cost V ((le_max_right m m').trans hV)
  have hy : 0≤∫ x,(Y x)^2 := integral_nonneg (fun _ => sq_nonneg _)
  have eq : σ*(-(Θ/σ/2))= -(Θ/2) := by field_simp
  have z₁ : σ*((1+65*(2*B'*V^(2/3-a))^2)/4)≤V^(4/3-a-2*κ)/256 :=
    le_trans (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right s₁ (by positivity : 0≤(1+65*(2*B'*V^(2/3-a))^2)/4))) z
  have out := mul_le_mul_of_nonneg_left pay sp.le
  rw [←mul_assoc,eq] at out
  linarith only [out,mul_le_mul_of_nonneg_right z₁ hy]
end KS.Stability


