import KS.Stability.DeepWings.DeepLinearCost
import KS.Stability.Estimates.ProtectedStoppedMeasuredDeep
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal
namespace KS.Stability
theorem macro_flank_scaled_linear_reserve {a g : ℝ} (ha : 0<a) (hg : 0<g ∧ g<1) {κ : ℝ} (gap : 2*κ<a) (power : 0<4/3-a-2*κ) (L : ℝ) (L1 : 1≤L) :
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
      -((L*Θ)/2)*(∫ x,physicalKSHeightLinearTerm φ hφ t x*(Y x)^2)≤(∫ x,(deriv (deriv Y) x)^2)/16+
        (V^(4/3-a-2*κ)/256)*(∫ x,(Y x)^2) := by
  obtain ⟨B,hB,H⟩ := physicalKS_four_local_jets_of_amplitude_protected_past
  obtain ⟨m,hm,S⟩ := stopped_deep_curvature_budget ha hg
  obtain ⟨k,_,pay⟩:=deep_linear_cost (one_le_mul_of_one_le_of_one_le L1 hB) gap power
  refine ⟨max m k,hm.trans_le (le_max_left ..),?_⟩
  intro V₀ n φ hφ j t Y V Θ ht h0 hV hθ hL hp hY hD hA hA' hN hN' hN''
  have mv : m≤V:=(le_max_left ..).trans hV
  have kv : k≤V:=(le_max_right ..).trans hV
  apply le_trans (supported_actual_pressure φ hφ ht (L*Θ) (2*(L*B)*V^(2/3-a)) Y ?_ hY hD hA hA' hN hN' hN'')
  · exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (pay V kv) (integral_nonneg (fun x=>sq_nonneg (Y x))))

  filter_upwards [hp] with x hx
  intro active
  obtain ⟨p,hV1,hPast,hAmp⟩ := hx active
  have K := H φ hφ p t x V hV1 hPast hAmp 1 (by norm_num)
  simp only [iteratedDeriv_one,Nat.cast_one,show (1+(1:ℝ)/3)=4/3 by norm_num] at K
  have vp : 0<V := zero_lt_one.trans_le hV1
  have pre := scaleAmplitude_prefix_ge h0 hg mv
  have ts : 0≤Θ := Finset.sum_nonneg (fun i _ => by
    rw [hθ]
    exact Real.rpow_nonneg ((zero_lt_one.trans hm).le.trans (pre i.val (Nat.le_of_lt_succ i.isLt))) _)
  rw [abs_mul,abs_mul,abs_of_nonneg ts,abs_of_nonneg (zero_le_one.trans L1),mul_assoc]
  have z := mul_le_mul (S V₀ n φ hφ j h0 mv hθ hL).1 K (abs_nonneg _) (by positivity)
  have he : V^(-2/3-a)*V^(4/3:ℝ)=V^(2/3-a) := by rw [←Real.rpow_add vp]; congr 1; ring
  change Θ*|deriv (physicalKSHeightSlope φ hφ t) x|≤(2*V^(-2/3-a))*(B*V^(4/3:ℝ)) at z
  have base : Θ*|deriv (physicalKSHeightSlope φ hφ t) x|≤2*B*V^(2/3-a):=z.trans_eq (by calc
    _ = 2*B*(V^(-2/3-a)*V^(4/3:ℝ)) := by ring
    _ = _ := by rw [he])
  exact (mul_le_mul_of_nonneg_left base (zero_le_one.trans L1)).trans_eq (by ring)

end KS.Stability
