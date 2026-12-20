import KS.Stability.Flanks.ShapeCutoff
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- The selected translating squared cutoff has one exact spatial
variation and one mass proportional to rad, throughout the schedule. -/
theorem macro_flank_shape_cutoff_mass :
    ∃ J M : ℝ,0≤J ∧ 0≤M ∧ ∀ z rad : ℝ,0<rad →
    let ψ:=macroFlankShapeCutoff rad z
    let χ:=fun x=>(ψ x)^2
    (∫ x,|deriv χ x|)=J ∧ (∫ x,χ x)=rad*M ∧
    ∀ l r : ℝ,l≤r → (∫ x in l..r,χ x)≤rad*M := by
  let b:=hLUnitBump
  let f:=fun y : ℝ=>(b y)^2
  let J:=∫ x,|deriv f x|
  let M:=∫ x,f x
  refine ⟨J,M,integral_nonneg (fun _=>abs_nonneg _),integral_nonneg (fun _=>sq_nonneg _),?_⟩
  intro z rad rp ψ χ
  have D (x : ℝ) : |deriv χ x|=rad⁻¹*|deriv f (rad⁻¹*(x-z))|:=by
    have base:=(((b.contDiff : ContDiff ℝ 1 (b:ℝ→ℝ)).pow 2).differentiable (by decide) (rad⁻¹*(x-z))).hasDerivAt
    change HasDerivAt f (deriv f (rad⁻¹*(x-z))) _ at base
    have dx:=base.comp x (((hasDerivAt_id x).sub_const z).const_mul rad⁻¹)
    change HasDerivAt χ (deriv f (rad⁻¹*(x-z))*(rad⁻¹*1)) x at dx
    rw [dx.deriv,mul_one,abs_mul,abs_of_pos (inv_pos.mpr rp),mul_comm]
  have mass : (∫ x,χ x)=rad*M:=by
    change (∫ x,f (rad⁻¹*(x-z)))=_
    rw [integral_sub_right_eq_self (fun x : ℝ=>f (rad⁻¹*x)) z (μ:=volume),
      Measure.integral_comp_mul_left f,inv_inv,abs_of_pos rp,smul_eq_mul]
  refine ⟨?_,mass,?_⟩
  · simp_rw [D]
    rw [integral_const_mul,integral_sub_right_eq_self (fun x : ℝ=>|deriv f (rad⁻¹*x)|) z (μ:=volume),
      Measure.integral_comp_mul_left (fun x : ℝ=>|deriv f x|),inv_inv,abs_of_pos rp,smul_eq_mul]
    change rad⁻¹*(rad*J)=J;field_simp
  intro l r lr
  have smooth : Continuous χ:=((b.contDiff : ContDiff ℝ 1 (b:ℝ→ℝ)).continuous.comp
    (continuous_const.mul (continuous_id.sub continuous_const))).pow 2
  have cutoff : HasCompactSupport ψ:=HasCompactSupport.intro (K:=Icc (z-2*rad) (z+2*rad)) isCompact_Icc (by
    intro x hx;apply b.zero_of_le_dist
    change 2≤dist (rad⁻¹*(x-z)) 0;rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (inv_pos.mpr rp),mul_comm,←div_eq_mul_inv,le_div_iff₀ rp]
    by_contra! h;obtain ⟨a,b⟩:=abs_lt.mp h;apply hx;constructor <;> linarith)
  have cut : HasCompactSupport χ:=by simpa only [χ,pow_two,Pi.mul_def] using cutoff.mul_right (f':=ψ)
  rw [←mass,intervalIntegral.integral_of_le lr]
  exact setIntegral_le_integral (smooth.integrable_of_hasCompactSupport cut) (Eventually.of_forall fun x=>sq_nonneg _)
end KS.Stability
