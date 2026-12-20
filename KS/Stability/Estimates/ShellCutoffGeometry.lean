import KS.Stability.PhysicalSpace.LinearizedHeightCutoffFamily
import KS.Stability.Estimates.CutoffNearData
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Fixed reference bump, with constants selected before the location, width,
and either solution. At smaller physical radii the nth jet costs w^(-n). -/
theorem shell_cutoff_geometry : ∃ K : ℝ,0≤K ∧ ∀ (o w : ℝ),0<w →
    ∃ q dq ddq : C(ℝ,ℝ), (∀ x,HasDerivAt q (dq x) x) ∧ (∀ x,HasDerivAt dq (ddq x) x) ∧
      (∀ x,0≤q x ∧ q x≤1) ∧ (∀ x, |x-o| < w → q x=1 ∧ dq x=0 ∧ ddq x=0) ∧
      (∀ x,2*w< |x-o| → q x=0 ∧ dq x=0 ∧ ddq x=0) ∧
      ∀ x, |dq x| ≤ w⁻¹*K ∧ |ddq x| ≤ w⁻¹^2*K := by
  obtain ⟨K,hK,cap⟩ := physicalLinearizedHeightCutoff_derivative_cap
  refine ⟨K,hK,?_⟩
  intro o w hw
  let f := physicalLinearizedHeightCutoff 1
  let z : C(ℝ,ℝ) := ⟨fun x => (x-o)/w,(continuous_id.sub continuous_const).div_const w⟩
  have sm : ContDiff ℝ 4 f := physicalLinearizedHeightCutoff_smooth 1
  let j (n : ℕ) (hn : n≤4) : C(ℝ,ℝ) := ⟨fun x => w⁻¹^n*iteratedDeriv n f (z x),
    continuous_const.mul ((sm.continuous_iteratedDeriv n (by exact_mod_cast hn)).comp z.continuous)⟩
  have hd (n : ℕ) (hn : n<4) (x : ℝ) :
      HasDerivAt (j n hn.le) ((j (n+1) hn) x) x := by
    have hz : HasDerivAt z (1/w) x := ((hasDerivAt_id x).sub_const o).div_const w
    have H := (((sm.differentiable_iteratedDeriv n (by exact_mod_cast hn) (z x)).hasDerivAt).comp x hz).const_mul (w⁻¹^n)
    change HasDerivAt (fun t => w⁻¹^n*iteratedDeriv n f (z t)) (w⁻¹^(n+1)*iteratedDeriv (n+1) f (z x)) x
    convert H using 1 <;> first | rfl | (rw [iteratedDeriv_succ,pow_succ]; ring)
  refine ⟨j 0 (by decide),j 1 (by decide),j 2 (by decide),hd 0 (by decide),hd 1 (by decide),?_,?_,?_,?_⟩
  · intro x
    simpa [j,f] using (show 0≤f (z x) ∧ f (z x)≤1 from
      ⟨(physicalLinearizedHeightCutoff_geometry zero_lt_one (z x)).1,(physicalLinearizedHeightCutoff_geometry zero_lt_one (z x)).2.1⟩)
  · intro x hx
    have h : |z x| < 1 := by change |(x-o)/w| < 1; rw [abs_div,abs_of_pos hw,div_lt_iff₀ hw]; simpa using hx
    have A := (physicalLinearizedHeightCutoff_geometry zero_lt_one (z x)).2.2.1 h
    change w⁻¹^0*iteratedDeriv 0 f (z x)=1 ∧ w⁻¹^1*iteratedDeriv 1 f (z x)=0 ∧ w⁻¹^2*iteratedDeriv 2 f (z x)=0
    simp only [f,A]; norm_num
  · intro x hx
    have h : 2*1< |z x| := by change 2*1< |(x-o)/w|; rw [abs_div,abs_of_pos hw,lt_div_iff₀ hw]; simpa using hx
    have A := (physicalLinearizedHeightCutoff_geometry zero_lt_one (z x)).2.2.2 h
    change w⁻¹^0*iteratedDeriv 0 f (z x)=0 ∧ w⁻¹^1*iteratedDeriv 1 f (z x)=0 ∧ w⁻¹^2*iteratedDeriv 2 f (z x)=0
    simp only [f,A,mul_zero,and_self]
  · intro x
    have bd (n : ℕ) (hn : 1≤n) (hn' : n≤4) : |(j n hn') x| ≤ w⁻¹^n*K := by
      change |w⁻¹^n*iteratedDeriv n f (z x)| ≤ _
      rw [abs_mul,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hw.le) n)]
      exact mul_le_mul_of_nonneg_left (by simpa only [div_one] using cap 1 (z x) n le_rfl hn hn') (by positivity)
    exact ⟨by simpa only [pow_one] using bd 1 (by decide) (by decide),bd 2 (by decide) (by decide)⟩
end KS.Stability