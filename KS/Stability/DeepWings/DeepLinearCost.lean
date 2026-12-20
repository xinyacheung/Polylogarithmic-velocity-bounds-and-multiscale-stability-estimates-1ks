import KS.Stability.Estimates.StoppedSupportedLinearPressure
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal
namespace KS.Stability
theorem deep_linear_cost {a κ B : ℝ} (hB : 1≤B) (hκ : 2*κ<a) (hE : 0<4/3-a-2*κ) :
    ∃ m : ℝ,1<m ∧ ∀ V≥m,(1+65*(2*B*V^(2/3-a))^2)/4≤V^(4/3-a-2*κ)/256 := by
  let E : ℝ := 4/3-a-2*κ
  let gap := a-2*κ
  let C := 260*B^2
  have hc : 0<C := by dsimp [C]; positivity
  have hgap : 0<gap := sub_pos.mpr hκ
  have h₀ := (tendsto_rpow_neg_atTop hE).eventually_lt_const (by norm_num : (0:ℝ)<1/128)
  have h₁ := (tendsto_rpow_neg_atTop hgap).eventually_lt_const (by positivity : 0<(1:ℝ)/(128*C))
  obtain ⟨m,hm⟩ := eventually_atTop.1 (h₀.and h₁)
  refine ⟨max 2 m,lt_of_lt_of_le (by norm_num) (le_max_left ..),?_⟩
  intro V hV
  have vp : 0<V := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) ((le_max_left ..).trans hV)
  obtain ⟨q₀,q₁⟩ := hm V ((le_max_right ..).trans hV)
  change V^(-E)<1/128 at q₀
  change V^(-gap)<1/(128*C) at q₁
  have pos := Real.rpow_pos_of_pos vp E
  have inv : V^(-E)*V^E=1 := by rw [←Real.rpow_add vp]; simp
  have prod : V^(-gap)*V^E=(V^(2/3-a))^2 := by
    rw [←Real.rpow_add vp,←Real.rpow_mul_natCast vp.le]; congr 1; dsimp [gap,E]; ring
  have A := mul_le_mul_of_nonneg_right q₀.le pos.le
  rw [inv] at A
  have Z := (lt_div_iff₀ (by positivity : 0<128*C)).mp q₁
  have Z' := mul_le_mul_of_nonneg_right Z.le pos.le

  have bound : 128*C*(V^(2/3-a))^2≤V^E := by rw [←prod]; nlinarith only [Z']
  dsimp only [C,E] at A bound
  nlinarith only [A,bound]
end KS.Stability
