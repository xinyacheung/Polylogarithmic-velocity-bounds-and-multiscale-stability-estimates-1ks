import KS.Stability.SeparatedScales.PolylogWholeLineShortResidual
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- Root-node residual at a real age 2/M with the common frozen velocity
cap from [1,T]. This uses the original global height gauge at both
nodes and has no long-history assumption. -/
theorem actual_polylog_root_short_step :
    ∃ C : ℝ,0≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (M T : ℝ),8≤M →
      (∀ t∈Icc (1:ℝ) T,∀ x,|physicalKSHeightSlope φ hφ t x|≤M) →
      ∀ s,2≤s → s+2/M≤T → ∀ x,
      |physicalKSHeight φ hφ (s+2/M) x-
        polylogHopfLax (physicalKSHeight φ hφ s) (2/M) x|≤C*M^(7/8:ℝ) := by
  obtain ⟨C,c0,step⟩ := actual_polylog_whole_line_short_residual
  refine ⟨C,c0,?_⟩
  intro φ hφ M T M8 cap s s2 top x
  let r := M^(-(1/3:ℝ))
  have Mp : 0<M := by linarith
  have rp : 0<r := Real.rpow_pos_of_pos Mp _
  have cube : r^3=M⁻¹ := by
    dsimp only [r]
    rw [←Real.rpow_natCast,←Real.rpow_mul Mp.le]
    norm_num [Real.rpow_neg_one]
  have rhalf : r≤1/2 := by
    have H := Real.rpow_le_rpow_of_nonpos (show (0:ℝ)<8 by norm_num) M8
      (show -(1/3:ℝ)≤0 by norm_num)
    have E : (8:ℝ)^(-(1/3:ℝ))=1/2 := by
      rw [show (8:ℝ)=(2:ℝ)^3 by norm_num,←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      norm_num [Real.rpow_neg_one]
    exact H.trans_eq E
  have r4 : 4*r^4≤1/4 := by
    have H := pow_le_pow_left₀ rp.le rhalf 4
    norm_num at H
    linarith only [H]
  have floor : 1≤s-4*r^4 := by linarith only [s2,r4]
  have time : 2*r^3=2/M := by rw [cube,div_eq_mul_inv]
  have A := step φ hφ s r rp (rhalf.trans (by norm_num)) (zero_lt_one.trans_le floor)
    (fun t ht y => by
      simpa only [physicalKSGalileanVelocity,zero_mul,add_zero,sub_zero,cube,inv_inv] using
        cap t ⟨floor.trans ht.1,ht.2.trans (by simpa only [time] using top)⟩ y) x
  have gauge (t : ℝ) : physicalKSGalileanHeight φ hφ 0 s t=physicalKSHeight φ hφ t := by
    funext y
    simp [physicalKSGalileanHeight]
  simpa only [gauge,time,cube,inv_inv,div_eq_mul_inv] using A

end KS.Stability
