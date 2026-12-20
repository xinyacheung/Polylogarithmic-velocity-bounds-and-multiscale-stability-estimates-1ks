import KS.Stability.FiniteIntervals.HLActualBudgetRings
import KS.Stability.FiniteIntervals.HLActualNormalizedResidual
import KS.Stability.FiniteIntervals.HLActualMeanRings
import KS.Stability.FiniteIntervals.HLActualCovarianceBudget
import KS.Stability.FiniteIntervals.HLJointBudget
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
theorem finite_HL_actual_contact_excluded (E R₀ c : ℝ) (hE : 0≤E) (hR : 4≤R₀) (hc : 0<c) :
    ∃ H : ℝ, 0≤H ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L temp t y m₀ ρ w D drop : ℝ}, 1≤L → r^2≤1 → 0<temp → 1/L≤temp → temp≤1 →
    0<w → w≤1 → 0<ρ → |m₀|≤1 → 0<D → D≤R₀ → 6*w/ρ≤D/512 →
    |temp*(-2/ρ)|≤D^2 → H*temp^2≤D^2/128 → temp*(H*temp^2)≤D/512 →
    (∀ s∈Icc (t-3*w) (t+3*w),0<epoch+r^4*(L*s)) →
    let q := -(m₀^2/2)-D
    let F := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let ψ := hLCapTest (F t y) t y q m₀ ρ
    let χ := hLCut t y w
    let W := finiteProtectedHLGibbsWeight ψ F χ temp
    let S := Icc (t-3*w) (t+3*w) ×ˢ Icc (y-3*w) (y+3*w)
    let μ := (volume.restrict (Ioc (t-3*w) (t+3*w))).prod (volume.restrict (Ioc (y-3*w) (y+3*w)))
    let ν := (L^3)⁻¹
    let η := r^2/L
    let e := fun s z => -ν*iteratedDeriv 3 (U s) z-η*deriv (U s) z
    let A := ∫ z,W z.1 z.2 ∂μ
    (∀ s∈Icc (t-3*w) (t+3*w),∀ z∈Icc (y-3*w) (y+3*w), |U s z|≤1 ∧ |e s z|≤E) →
    c*temp^2≤A → 4*temp*Real.log (1/temp)≤drop →
    (∀ s∈Icc (t-3*w) (t+3*w),∀ z∈Icc (y-3*w) (y+3*w),
        deriv (fun v => χ v z) s≠0 ∨ deriv (χ s) z≠0 → ψ s z-F s z≤ -drop) →
    (∀ z∈S,|deriv (U z.1) z.2/L|≤R₀ ∧ |iteratedDeriv 2 (U z.1) z.2/L^2|≤R₀ ∧
        |iteratedDeriv 3 (U z.1) z.2/L^3|≤R₀) →
    (ν/temp^3)*finiteProtectedHLFourthCostCoefficient R₀ 1 (1/16)+4*η/temp≤1/128 →
    (ν/temp^3)*(2*(R₀^2+4)/(4*(1/16 : ℝ)))≤1/512 → η/temp≤1/512 →
    temp*η^2/(4*(1/16 : ℝ)*ν)≤D/64 → False := by
  obtain ⟨K,hK,means⟩ := finite_HL_actual_mean_rings
  obtain ⟨J,hJ,rings⟩ := finite_HL_actual_budget_rings R₀ (1/16) c (by linarith) hc
  let H := max (36*K/c) J
  have large : 36*K/c≤H := le_max_left .. 
  have big : J≤H := le_max_right ..
  refine ⟨H,hJ.trans big,?_⟩
  intro φ hφ p epoch x₀ r L temp t y m₀ ρ w D drop hL hr hp lo hi hw w₁ hρ mb hD hDR narrow curv
    small tiny htime q F U ψ χ W S μ ν η e A cap mass floor dropRing jets hcost hc₀ hk pen
  have Ap : 0<A := (mul_pos hc (sq_pos_of_pos hp)).trans_le mass
  have lpos : 0<L := lt_of_lt_of_le zero_lt_one hL
  let m := (∫ z,W z.1 z.2*U z.1 z.2 ∂μ)/A
  let v := fun z : ℝ × ℝ => U z.1 z.2-m
  let V := (∫ z,W z.1 z.2*(v z)^2 ∂μ)/A
  have ⟨X,T⟩ := means (q:=q) (m₀:=m₀) (ρ:=ρ) φ hφ lpos hE hw w₁ hp hc htime cap mass floor dropRing
  have close (x : ℝ) (hx : |x|/A≤(36*K/c)*temp^2) : temp*|x|/A≤D/512 := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_right large (sq_nonneg _))) hp.le).trans tiny
  obtain ⟨hm,hV,V₄,bd,mean,cov⟩ := finite_HL_actual_covariance_budget φ hφ lpos hE hρ hw hp mb
    htime cap Ap hD narrow (close _ X) (close _ T)
  change |m|≤1 at hm
  change 0≤V at hV
  change V≤4 at V₄
  have J₀ := rings (q:=q) (m₀:=m₀) (m:=m) (V:=V) (ρ:=ρ) φ hφ hL hr hp lo hi hw w₁ hE
    (hm.trans (by linarith)) (by rw [abs_of_nonneg hV]; linarith) (by rwa [abs_of_pos hD])
    htime cap mass floor dropRing (fun z hz => ⟨(bd z hz).1.trans hDR,(bd z hz).2.trans (by linarith),jets z hz⟩)
  have heps : 0<(1/16 : ℝ) := by norm_num
  have ent := finite_HL_actual_normalized_entropy (q:=q) (m₀:=m₀) (m:=m) (V:=V) (ρ:=ρ)
    φ hφ lpos zero_le_one hE hw hρ hp heps hV hDR (by linarith : 1≤R₀) (by simpa only [one_mul] using curv : |temp*(-2/ρ)|≤1*D^2)
    htime cap bd Ap rfl
  obtain ⟨σ,hs,pr⟩ := finite_HL_actual_normalized_residual (q:=q) (m₀:=m₀) (m:=m) (ρ:=ρ)
    φ hφ lpos zero_le_one hE hw hp heps hDR htime cap bd Ap
  have wz (z : ℝ × ℝ) : 0≤W z.1 z.2 := mul_nonneg (Real.exp_pos _).le (mul_nonneg hLUnitBump.nonneg hLUnitBump.nonneg)
  have lift (x : ℝ) (hx : |x|/A≤J*temp^2) : x/A≤D^2/128 :=
    ((div_le_div_of_nonneg_right (le_abs_self x) Ap.le).trans hx).trans ((mul_le_mul_of_nonneg_right big (sq_nonneg _)).trans small)
  apply finite_HL_joint_budget hD hV _ _ mean pr ent hcost hc₀ hk pen cov (lift _ J₀.1) (lift _ (J₀.2 σ hs))
  · exact div_nonneg (integral_nonneg (fun z => mul_nonneg (wz z) (by positivity))) Ap.le
  · exact mul_nonneg (mul_nonneg hp.le (by positivity)) (div_nonneg (integral_nonneg (fun z => mul_nonneg (wz z) (sq_nonneg _))) Ap.le)

end KS.Stability

