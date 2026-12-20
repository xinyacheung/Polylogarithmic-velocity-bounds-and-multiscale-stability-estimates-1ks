import KS.Stability.DeepWings.ActualCenteredSquare
import KS.Stability.PhysicalSpace.TwoFlankWeight
open Set MeasureTheory Filter SchwartzMap
namespace KS.Stability

/-- On a positive-jump time slice, the same observed midpoint and raw
half-jump give a legal competitor for the gated energy. Its squared
error costs only the short central strip and the two sampled variances. -/
theorem macro_flank_gate_comparison (Φ : ℝ→ℝ) {Z : ℝ} (zp : 0≤Z)
    (cf : Continuous Φ) (wave : ∀ y,|Φ y|≤Z)
    (dint : Integrable (fun y=>|Φ y-(if y≤0 then 1 else -1)|)) :
    ∃ B : ℝ,1≤B ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {t z V h rad k l r : ℝ},
    0<t → 1≤V → 1≤h*V → ∀ rp : 0<rad,0<k → k^3≤V → l≤r →
    let m:=physicalTwoFlankCenter φ hφ rad rp t z
    let A:=physicalTwoFlankHalfJump φ hφ rad rp t z
    let L:=physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel rad rp.ne') z) t
    let R:=physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel (-rad) (neg_ne_zero.mpr rp.ne')) z) t
    let U:=physicalKSHeightSlope φ hφ t
    A=k^3 → ∀ χ ζL ζR : ℝ→ℝ,Continuous χ → HasCompactSupport χ →
    Continuous ζL → Continuous ζR → HasCompactSupport ζL → HasCompactSupport ζR →
    (∀ x,χ x∈Icc (0:ℝ) 1) → (∀ x,0≤ζL x ∧ 0≤ζR x) →
    (∀ x,χ x≠0 → 16*h*V< |x-z| → (x≤z → 1≤ζL x) ∧ (z<x → 1≤ζR x)) →
    (∀ x,χ x≠0 → |U x-m|≤2*V) →
    (∫ x in l..r,χ x*(U x-(m+k^3*Φ (k*(x-z))))^2/2)≤B*(h*V)*V^2+
      (∫ x,ζL x*(U x-L)^2)+(∫ x,ζR x*(U x-R)^2) := by
  let I:=∫ y,|Φ y-(if y≤0 then 1 else -1)|
  have ip : 0≤I:=integral_nonneg (fun _=>abs_nonneg _)
  let B:=144+(Z+5)*I
  have bp : 0≤(Z+5)*I:=by positivity
  refine ⟨B,by dsimp only [B];linarith only [bp],?_⟩
  intro φ hφ t z V h rad k l r tp V1 hV rp kp kV lr m A L R U eq χ ζL ζR cc ck lc rc lk rk range pos cover cap
  have vp:=zero_lt_one.trans_le V1
  have a0:=pow_nonneg kp.le 3
  have mid : m=(L+R)/2:=rfl
  have amp : (L-R)/2=k^3:=eq
  have ends : |m+k^3-L|≤0 ∧ |m-k^3-R|≤0:=by
    rw [show m+k^3-L=0 by linarith only [mid,amp],show m-k^3-R=0 by linarith only [mid,amp],abs_zero]
    exact ⟨le_rfl,le_rfl⟩
  have raw:=actual_deep_wing_centered_square φ hφ (c:=16*h*V) (z:=z) (M:=2*V) (a:=k^3)
    (m:=m) (E:=0) tp (by linarith only [hV]) zp (by positivity) a0 kp Φ χ ζL ζR L R
    cf cc ck lc rc lk rk range pos wave dint ends cover cap
  let F:=fun x=>χ x*(U x-m-k^3*Φ (k*(x-z)))^2
  have uc:=(physicalKSHeightSlope_space_contDiff_four φ hφ tp).continuous
  have fc : Continuous F:=cc.mul (((uc.sub continuous_const).sub (continuous_const.mul
    (cf.comp (continuous_const.mul (continuous_id.sub continuous_const))))).pow 2)
  have fI : Integrable F volume:=fc.integrable_of_hasCompactSupport (ck.mul_right (f':=fun x=>(U x-m-k^3*Φ (k*(x-z)))^2))
  have whole := setIntegral_le_integral (s:=Ioc l r) fI (Eventually.of_forall (fun x=>mul_nonneg (range x).1
    (sq_nonneg (U x-m-k^3*Φ (k*(x-z))))))
  have k2 : k^2≤V:=by
    by_cases small : k≤1
    · exact (pow_le_one₀ kp.le small).trans V1
    · nlinarith only [kV,mul_nonneg (sq_nonneg k) (sub_nonneg.mpr (le_of_not_ge small))]
  have cost : k^3*(2*(2*V)+k^3*(Z+1))*k⁻¹≤(Z+5)*V^2:=by
    have H:=mul_le_mul_of_nonneg_right kV (by positivity : 0≤Z+1)
    calc
      _ = k^2*(2*(2*V)+k^3*(Z+1)):=by field_simp
      _ ≤ V*(2*(2*V)+V*(Z+1)):=mul_le_mul k2 (by linarith only [H]) (by positivity) vp.le
      _ = _ := by ring
  have core : 2*V+k^3≤3*V:=by linarith only [kV]
  have sq:=(pow_le_pow_left₀ (by positivity : 0≤2*V+k^3) core 2)
  have chip:=mul_le_mul_of_nonneg_left sq (show 0≤h*V by linarith only [hV])
  have extend:=mul_le_mul_of_nonneg_right hV (mul_nonneg bp (sq_nonneg V))
  have total:=whole.trans raw
  rw [intervalIntegral.integral_of_le lr]
  simp_rw [show ∀ x,U x-(m+k^3*Φ (k*(x-z)))=U x-m-k^3*Φ (k*(x-z)) by intro x;ring,div_eq_mul_inv]
  rw [integral_mul_const]
  change (∫ x in Ioc l r,F x)*2⁻¹≤_
  change (∫ x in Ioc l r,F x)≤_ at total
  dsimp only [B]
  change 0≤I at ip
  change _≤2*(16*h*V)*(2*V+k^3)^2+2*((∫ x,ζL x*(U x-L)^2)+(∫ x,ζR x*(U x-R)^2))+
    2*(0:ℝ)^2*(_)+k^3*(2*(2*V)+k^3*(Z+1))*k⁻¹*I at total
  linarith only [total,chip,mul_le_mul_of_nonneg_right cost ip,extend,mul_nonneg bp (sq_nonneg V)]
end KS.Stability
