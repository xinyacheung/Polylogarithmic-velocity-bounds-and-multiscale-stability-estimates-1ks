import KS.Stability.Estimates.UniformBackgroundK
import KS.Stability.PhysicalSpace.NaturalFirstDerivative
open Set
open scoped NNReal
namespace KS.Stability

/-- Uniform amplitude and first natural derivative on every late physical
window, with an absolute Q fixed before the radius. -/
theorem uniform_window_caps :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ R : ℝ≥0, ∃ D : ℝ, 1 ≤ D ∧ ∀ t : ℝ, 0 ≤ t →
      let k := D*Real.exp t
      1 ≤ k ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ), ‖h1D1 φ‖ ≤ (R:ℝ) →
        ∀ v ∈ Icc 2 t, ∀ x, |physicalKSHeightSlope φ hφ v x| ≤ k^3 ∧
          |deriv (physicalKSHeightSlope φ hφ v) x| ≤ Q*k^4 := by
  obtain ⟨Q,hQ,H⟩ := physicalKS_first_derivative_natural_age
  refine ⟨Q,hQ,?_⟩
  intro R
  obtain ⟨D,hD,Hk⟩ := uniform_background_k R
  refine ⟨D,hD,?_⟩
  intro t ht k
  obtain ⟨hk,hAmp⟩ := Hk t ht
  refine ⟨hk,?_⟩
  intro φ hφ hR v hv x
  have hM : 1 ≤ k^3 := one_le_pow₀ hk (n:=3)
  let d := (k^3)^(-(4/3):ℝ)
  have hd : 0 < d := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) _
  have hd₁ : d ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM (by norm_num)
  let a : ℝ≥0 := ⟨v-d,by linarith only [hv.1,hd₁]⟩
  let T : ℝ≥0 := ⟨v,by linarith only [hv.1]⟩
  have ha : 0 < a := by change 0<v-d; linarith only [hv.1,hd₁]
  have haT : a ≤ T := by change v-d ≤ v; linarith
  let z : Icc (a:ℝ) (T:ℝ) := ⟨v,haT,le_rfl⟩
  have h := H φ hφ a T ha haT z (k^3) hM (by change v-(v-d)=d; ring)
    (fun s hs => hAmp φ hφ hR s ⟨(show 1 ≤ a.val by change 1 ≤ v-d; linarith only [hv.1,hd₁]).trans hs.1,hs.2.trans hv.2⟩) x
  have hp : (k^3)^(4/3:ℝ)=k^4 := by
    rw [← Real.rpow_natCast_mul (zero_le_one.trans hk)]; norm_num; rfl
  exact ⟨hAmp φ hφ hR v ⟨(by norm_num : (1:ℝ) ≤ 2).trans hv.1,hv.2⟩ x,h.trans_eq (congrArg (Q*·) hp)⟩

end KS.Stability
