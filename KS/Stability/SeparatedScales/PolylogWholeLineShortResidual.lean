import KS.Stability.SeparatedScales.PolylogPhysicalShortHopfLax
import KS.Stability.SeparatedScales.PolylogShortResidualPowers
import Mathlib.Analysis.Calculus.MeanValue
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- The unclipped action used by real discrete Hopf–Lax iteration. -/
noncomputable def polylogHopfLax (H : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  sInf (Set.range (shallowForesightAction H τ x))

/-- Whole-line minimizers are captured by the same true finite birth
interval. The comparison uses the common global slope bound. -/
theorem actual_polylog_whole_hopf_lax_eq_clipped {H : ℝ → ℝ} {M τ x R : ℝ} (tp : 0<τ)
    (mp : 0≤M) (wide : 2*τ*M≤R)
    (lip : ∀ y z : ℝ,|H y-H z|≤M*|y-z|) :
    polylogHopfLax H τ x=finiteProtectedHLValue H (x-R) (x+R) τ x := by
  have Rp : 0≤R := (by positivity : 0≤2*τ*M).trans wide
  have hx : x∈Icc (x-R) (x+R) := ⟨by linarith,by linarith⟩
  obtain ⟨y,hy,hmin,eq,_⟩ := finiteProtectedHLValue_attained tp mp hx (fun y _ z _ => lip y z)
  rw [eq]
  apply IsLeast.csInf_eq
  refine ⟨⟨y,rfl⟩,?_⟩
  rintro _ ⟨z,rfl⟩
  by_cases hz : z∈Icc (x-R) (x+R)
  · exact hmin z hz
  · have far : R≤|z-x| := by
      by_contra! h
      obtain ⟨hl,hh⟩ := abs_lt.mp h
      exact hz ⟨by linarith,by linarith⟩
    have lipPrice := (neg_le_abs (H z-H x)).trans (lip z x)
    have D := mul_le_mul_of_nonneg_right (wide.trans far) (abs_nonneg (z-x))
    rw [←pow_two, sq_abs] at D
    have lower : H x≤shallowForesightAction H τ x z := by
      change H x≤H z+(x-z)^2/(2*τ)
      apply (mul_le_mul_iff_right₀ (show 0<2*τ by positivity)).mp
      field_simp [tp.ne']
      nlinarith only [mul_le_mul_of_nonneg_left lipPrice tp.le,D]
    exact (hmin x hx).trans (by simpa [shallowForesightAction] using lower)

/-- The actual two-sided root-node residual with physical time step
2/M and one common whole-line velocity cap M=r⁻³. -/
theorem actual_polylog_whole_line_short_residual :
    ∃ C : ℝ,0≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (s r : ℝ),0<r → r≤1 → 0<s-4*r^4 →
      let h := 2*r^3
      let F := physicalKSGalileanHeight φ hφ 0 s
      (∀ t∈Icc (s-4*r^4) (s+h),∀ y,|physicalKSGalileanVelocity φ hφ 0 s t y|≤(r^3)⁻¹) →
      ∀ x,|F (s+h) x-polylogHopfLax (F s) h x|≤C*((r^3)⁻¹)^(7/8:ℝ) := by
  obtain ⟨C,c1,localStep⟩ := actual_polylog_physical_short_hopf_lax
  refine ⟨9*C,by positivity,?_⟩
  intro φ hφ s r rp r1 sp h F cap x
  have ps : 0<s := sp.trans_le (sub_le_self s (by positivity))
  have hs : s∈Icc (s-4*r^4) (s+h) :=
    ⟨sub_le_self _ (by positivity),le_add_of_nonneg_right (by dsimp only [h]; positivity)⟩
  have dh (x : ℝ) := hasDerivAt_physicalKSGalileanHeight_space φ hφ 0 s s x ps
  have lip (y z : ℝ) : |F s y-F s z|≤(r^3)⁻¹*|y-z| :=
    Convex.norm_image_sub_le_of_norm_deriv_le (s:=univ) (fun w _ => (dh w).differentiableAt)
      (fun w _ => by rw [(dh w).deriv,Real.norm_eq_abs]; exact cap s hs w)
      convex_univ (mem_univ _) (mem_univ _)
  have room : 2*h*(r^3)⁻¹≤11 := by
    dsimp only [h]
    rw [mul_assoc, mul_assoc (2:ℝ) (r^3), mul_inv_cancel₀ (pow_ne_zero _ rp.ne')]
    norm_num
  have Q := actual_polylog_whole_hopf_lax_eq_clipped (show 0<h by dsimp only [h]; positivity)
    (show 0≤(r^3)⁻¹ by positivity) (x:=x) room lip
  rw [Q]
  have H := localStep φ hφ s x r rp r1 sp (fun t ht y _ => cap t ht y)
  have D := mul_le_mul_of_nonneg_left (actual_polylog_short_residual_powers r rp r1) (zero_le_one.trans c1)
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos rp)).mp
  calc
    _ ≤ C*(Real.sqrt (2*r⁻¹*Real.log (2+2*r⁻¹))+2*(r^2)^2*r⁻¹+Real.sqrt r⁻¹) := by
      simpa only [F,h,mul_comm] using H
    _ ≤ _ := D.trans_eq (by ring)

end KS.Stability
