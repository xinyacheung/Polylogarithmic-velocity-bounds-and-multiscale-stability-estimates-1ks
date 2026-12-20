import KS.Stability.FiniteIntervals.HLActualCapMass
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
theorem finite_HL_cap_mass_of_jets (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L a b l h t y q m ρ w temp M E : ℝ}
    (hL : 0<L) (hM : 0≤M) (hE : 0≤E) (hp : 0<temp) (wr : temp≤ρ) (ww : temp≤w)
    (hta : a≤t-temp) (htb : t+temp≤b) (hyl : l≤y-temp) (hyh : y+temp≤h)
    (htime : ∀ s∈Icc a b,0<epoch+r^4*(L*s)) :
    let F := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let ψ := hLCapTest (F t y) t y q m ρ
    let χ := hLCut t y w
    let W := finiteProtectedHLGibbsWeight ψ F χ temp
    (∀ τ∈Icc a b,∀ z∈Icc l h, |U τ z|≤M ∧
        |-(L^3)⁻¹*iteratedDeriv 3 (U τ) z-(r^2/L)*deriv (U τ) z|≤E) →
    4*temp^2*Real.exp (-(|q|+|m|+2+M^2/2+E+M)) ≤ ∫ s in a..b,∫ z in l..h,W s z := by
  intro F U ψ χ W cap
  apply finite_HL_cap_mass φ hφ hL hM hE hp wr ww hta htb hyl hyh htime cap
  have K := finite_HL_height_modulus φ hφ hL hM hE htime cap
  have hf : LipschitzOnWith ⟨M^2/2+E+M,by positivity⟩ (Function.uncurry F) (Icc a b ×ˢ Icc l h) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro v hv u hu
    rw [Real.dist_eq]
    change |F v.1 v.2-F u.1 u.2| ≤ (M^2/2+E+M) * dist v u
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,add_mul]
    exact (K u.1 hu.1 v.1 hv.1 u.2 hu.2 v.2 hv.2).trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity)) (mul_le_mul_of_nonneg_left (le_max_right ..) hM))
  have Cψ : Continuous (Function.uncurry ψ) := by
    change Continuous (fun v : ℝ × ℝ => F t y+q*(v.1-t)+m*(v.2-y)-((v.1-t)^2+(v.2-y)^2)/ρ)
    fun_prop
  have Cχ : Continuous (Function.uncurry χ) := by
    dsimp [Function.uncurry,χ,hLCut]
    exact (hLUnitBump.continuous.comp ((continuous_fst.sub continuous_const).div_const _)).mul
      (hLUnitBump.continuous.comp ((continuous_snd.sub continuous_const).div_const _))
  exact (Real.continuous_exp.comp_continuousOn ((Cψ.continuousOn.sub hf.continuousOn).div_const temp)).mul Cχ.continuousOn
end KS.Stability


