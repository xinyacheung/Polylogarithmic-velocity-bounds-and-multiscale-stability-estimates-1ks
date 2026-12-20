import KS.Stability.Reverse.JointLocalActualPhaseFit
import KS.Stability.Reverse.JointLocalActualCurvatureFit

open Set Filter MeasureTheory SchwartzMap
open scoped Topology

namespace KS.Stability

/-- On the complement of the physical shape clock, consume the actual
cut-off curvature threshold at the same minimizing phase. The shape-clock
exponent and the loss in the measured jump are independent. -/
theorem actual_deep_wing_shape_clock_fits_core :
    ∃ B ≥ 1, ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
      {p s a b u v r t k ξ m θ κ J Z C V T : ℝ},
    1≤V → 3*θ≤κ → 0<θ → 0<r → r^2≤1 → 0<a-4*r^4 →
    (∀ τ∈Icc (a-4*r^4) b,∀ z∈Icc (u-8*r) (v+8*r),
      |physicalKSGalileanVelocity φ hφ p s τ z|≤(r^3)⁻¹) →
    t∈Icc a b → 0<k → V^(-3*θ)≤J*k^3*r^3 →
    0≤J → 0≤Z → 1≤C → B*J^3+Z≤C →
    ∀ (Φ χ ψ : ℝ→ℝ),ContDiff ℝ 6 Φ → Continuous χ → HasCompactSupport χ →
    (∀ x,χ x∈Icc (0:ℝ) 1) →
    (∀ y, |Φ y|≤Z ∧ |deriv Φ y|≤Z ∧ |iteratedDeriv 6 Φ y|≤Z) →
    Integrable (deriv Φ) → Integrable (fun x => |x| * |deriv Φ x|) →
    Tendsto Φ atBot (𝓝 1) → Tendsto Φ atTop (𝓝 (-1)) →
    let U := physicalKSHeightSlope φ hφ t
    let R := fun x => U x-m-k^3*Φ (k*(x-ξ))
    let P := fun Y => ∫ x,χ x*(U x-m-k^3*Φ (k*(x-Y)))^2
    let loc := fun y => ξ+k⁻¹*y
    let τ := V^(-3*θ)
    let L := τ⁻¹^2
    let f := fun y => (U (loc y)-m)/k^3-Φ y
    (∀ Y,P ξ≤P Y) → (∀ y,|y|≤L → χ (loc y)=1) →
    (∀ x∈Ioo (ξ-L/k) (ξ+L/k), ψ x=1) →
    (∀ y, |y|≤L ∨ χ (loc y)≠0 → |U (loc y)-m|/k^3+Z≤C/τ) →
    (∫ x in {x : ℝ | L < |x|}, |deriv Φ x|)≤min 1 (T*τ^2) →
    (∀ y∈Icc (-L) L, loc y-p*(t-s)∈Icc u v) →
    (∫ x in (ξ-L/k)..(ξ+L/k),(deriv (deriv (ψ*R)) x)^2)≤(k^3)^3*V^(-30*κ) →
    (∀ y∈Icc (-L) L, |deriv f y|≤3*C*τ ∧
      |f y|≤C*τ*(3*(∫ x,|x| * |deriv Φ x|)+2*T+3*|y|)) ∧
    (∀ y, -L≤y → y+16*τ^4≤L →
      |iteratedDeriv 2 f y|≤99361*C*τ^13 ∧
      |iteratedDeriv 3 f y|≤6210*C*τ^9 ∧ |iteratedDeriv 4 f y|≤388*C*τ^5) := by
  obtain ⟨B,hB,high⟩ := reverse_joint_local_actual_curvature_fit
  refine ⟨B,hB,?_⟩
  intro φ hφ p s a b u v r t k ξ m θ κ J Z C V T V1 expord θp rp r1 sp amp
    tm kp precision Jp Zp C1 Cbig Φ χ ψ smooth cχ compact range cap dI mI lastL lastR
    U R P loc τ L f best flat cut magnitude tail room cost
  have Vp := zero_lt_one.trans_le V1
  have τp : 0<τ := Real.rpow_pos_of_pos Vp _
  have τ1 : τ≤1 := (Real.rpow_le_rpow_of_exponent_le V1 (by linarith : -3*θ≤0)).trans_eq (Real.rpow_zero V)
  have tp : 0<t := by linarith only [tm.1,sp,pow_nonneg rp.le 4]
  have τpow : τ^30=V^(-90*θ) := by
    dsimp only [τ]
    rw [←Real.rpow_natCast _ 30,←Real.rpow_mul Vp.le]
    congr 1
    push_cast
    ring
  have small : V^(-30*κ)≤τ^30 := by
    rw [τpow]
    exact Real.rpow_le_rpow_of_exponent_le V1 (by linarith)
  have scaled : (k^3)^3*V^(-30*κ)≤k^9*(C^2*τ^30) := by
    rw [←pow_mul]
    change k^9 * _≤_
    exact mul_le_mul_of_nonneg_left
      (small.trans (le_mul_of_one_le_left (pow_nonneg τp.le _) (one_le_pow₀ C1))) (pow_nonneg kp.le _)
  have pay := cost.trans scaled
  refine ⟨?_,?_⟩
  · exact reverse_joint_local_actual_phase_fit tp kp τp τ1 (zero_le_one.trans C1) Φ χ ψ
      smooth cχ compact range Zp (fun y=>⟨(cap y).1,(cap y).2.1⟩) dI mI lastL lastR
      best flat cut magnitude tail pay
  · exact high (p:=p) (s:=s) (a:=a) (b:=b) (u:=u) (v:=v) (r:=r) (t:=t) (k:=k)
      (ξ:=ξ) (m:=m) (θ:=τ) rp r1 sp amp tm kp τp τ1 Jp Zp precision
      (sq_nonneg _) Cbig Φ ψ smooth (fun y=>(cap y).2.2) cut room pay

end KS.Stability
