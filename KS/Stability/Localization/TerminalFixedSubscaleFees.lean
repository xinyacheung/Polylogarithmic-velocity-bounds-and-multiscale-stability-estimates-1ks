import KS.Stability.Localization.ParentFailureCoefficients
open Set Filter
open scoped Topology
namespace KS.Stability
/-- Each fixed terminal subscale inherits the coercive coefficient and
positive size from the actual parent failure parameters. -/
theorem local_terminal_fixed_subscale_fees (B ρ : ℕ→ℝ) (bp : ∀ n,0<B n)
    (large : Tendsto B atTop atTop)
    (fee : Tendsto (fun n => (ρ n)^2*(B n)^(3/4:ℝ)) atTop (𝓝 0))
    (l : ℝ) (lp : 0<l) (l1 : l≤1) :
    let r := fun n => ρ n*(B n)^(1/6:ℝ)
    let L := fun n => (B n)^(5/6:ℝ)
    ∀ᶠ n in atTop,1≤l*L n ∧ ((r n)^2/(l*L n))^2≤4*((l*L n)^3)⁻¹ := by
  intro r L
  let σ := fun n => (B n)^(-(5/4:ℝ))
  obtain ⟨hl,hs,sq,_,ratio,_⟩ := local_parent_failure_coefficients B ρ bp large fee
  have grow : Tendsto L atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<5/6)).comp large
  have eventuallyLarge := grow.eventually_ge_atTop (1/l)
  have eventuallySmall := ratio.eventually_le_const (by norm_num : (0:ℝ)<1)
  filter_upwards [eventuallyLarge,eventuallySmall] with n big sml
  have bound : (r n)^2/L n≤σ n := by simpa only [one_mul] using (div_le_iff₀ (hs n)).mp sml
  have pos : 0≤(r n)^2/L n := div_nonneg (sq_nonneg _) (hl n).le
  have smax := pow_le_pow_left₀ pos bound 2
  rw [←sq n] at smax
  refine ⟨by simpa only [mul_comm] using (div_le_iff₀ lp).mp big,?_⟩
  have idr : ((r n)^2/(l*L n))^2=((r n)^2/L n)^2/l^2 := by ring
  rw [idr]
  calc _ ≤ ((L n)^3)⁻¹/l^2 := div_le_div_of_nonneg_right smax (sq_nonneg _)
       _ ≤ 4*((l*L n)^3)⁻¹ := by
          have enough : l≤4 := by linarith
          field_simp [lp.ne',(hl n).ne']
          exact div_le_div_of_nonneg_right enough (pow_nonneg (hl n).le 3)
end KS.Stability
