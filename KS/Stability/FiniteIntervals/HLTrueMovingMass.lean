import KS.Stability.FiniteIntervals.HLMassRayIdentity
import KS.Stability.FiniteIntervals.HLMassBirthFloor
import KS.Stability.FiniteIntervals.HLWeightedMass
import KS.Stability.FiniteIntervals.HLTrueResidualSlice
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- The first local mass is obtained from the true HJ height identity on
one old rectangle, without any fourth-power translation bound. The common
birth value is sampled once per moving endpoint, always at the same age. -/
theorem finite_HL_true_moving_mass (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p s x₀ r L a l h v D E : ℝ) (hL : 0<L) (ha : a<0) (hs : 0<s+r^4*(L*a))
    (hl : l≤ -10) (hh : 10≤h) (hv : |v|≤1) :
    let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L
    let H := finiteProtectedHLSlowHeight φ hφ p s x₀ r L
    (∀ t∈Icc (0:ℝ) 2,∀ x∈Icc l h,|U t x|≤1) →
    (∀ y∈Icc (-10:ℝ) 10,∀ w∈Icc (-10:ℝ) 10,|H 0 y-H 0 w-v*(y-w)|≤D) →
    (∀ y∈Icc (-6:ℝ) 6,finiteProtectedHLValue (H 0) l h 2 y-H 2 y≤E) →
    (∫ t in (0:ℝ)..2,∫ z in (-1:ℝ)..1,rayKernel z*((U t (v*t+4*z)-v)^2/2))≤
      D+E+2*((L^3)⁻¹*(rayKernelCost 3/4^3)+(r^2/L)*(rayKernelCost 1/4)) := by
  intro U H cap osc lower
  have pos (t : ℝ) (ht : 0≤t) : 0<s+r^4*(L*t) := by
    apply hs.trans_le; gcongr; exact ha.le.trans ht
  have vl := abs_le.mp hv
  have loc (t z : ℝ) (ht : t∈Icc (0:ℝ) 2) (hz : z∈Icc (-1:ℝ) 1) : v*t+4*z∈Icc (-6:ℝ) 6 := by
    have low := mul_le_mul_of_nonneg_right vl.1 ht.1
    have up := mul_le_mul_of_nonneg_right vl.2 ht.1
    constructor <;> linarith only [low,up,ht.2,hz.1,hz.2]
  have zero : (0:ℝ)∈Icc 0 2 := ⟨le_rfl,by norm_num⟩
  have two : (2:ℝ)∈Icc 0 2 := ⟨by norm_num,le_rfl⟩
  have lip (y : ℝ) (hy : y∈Icc l h) (w : ℝ) (hw : w∈Icc l h) : |H 0 y-H 0 w|≤|y-w| := by
    simpa only [Real.norm_eq_abs,one_mul] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C:=1)
      (fun z _ => (hasDerivAt_finiteProtectedHLSlowHeight_space φ hφ (p:=p) (x₀:=x₀) hL (pos 0 le_rfl) z).hasDerivWithinAt)
      (fun z hz => by simpa only [Real.norm_eq_abs] using cap 0 zero z hz) (convex_Icc l h) hw hy
  let pair := fun w : ℝ × ℝ => (s+r^4*(L*w.1),x₀+r*(L*(v*w.1+4*w.2))+p*((s+r^4*(L*w.1))-s))
  let e := fun t z => r^6*physicalKSHeightLinearTerm φ hφ (pair (t,z)).1 (pair (t,z)).2
  let m := fun t z => (U t (v*t+4*z)-v)^2/2
  have cp : Continuous pair := by dsimp [pair]; fun_prop
  have maps : MapsTo pair (Icc (0:ℝ) 2 ×ˢ Icc (-1:ℝ) 1) (Ioi 0 ×ˢ (univ : Set ℝ)) :=
    fun w hw => ⟨pos w.1 hw.1.1,mem_univ _⟩
  have ce : ContinuousOn (Function.uncurry e) (Icc (0:ℝ) 2 ×ˢ Icc (-1:ℝ) 1) :=
    (continuousOn_const (c:=r^6)).mul ((physicalKSHeightLinearTerm_continuousOn_positive φ hφ).comp (f:=pair) cp.continuousOn maps)
  have hc := (physicalKS_slope_joint_jet φ hφ 0 (by decide)).comp (f:=pair) cp.continuousOn maps
  simp only [iteratedDeriv_zero] at hc
  have cm : ContinuousOn (Function.uncurry m) (Icc (0:ℝ) 2 ×ˢ Icc (-1:ℝ) 1) :=
    ((((continuousOn_const (c:=r^3)).mul (hc.sub (continuousOn_const (c:=p)))).sub (continuousOn_const (c:=v))).pow 2).div_const 2
  apply finite_HL_weighted_mass cm ce
  · intro z hz
    have ray := finite_HL_mass_ray φ hφ p s x₀ r L a 0 2 (4*z) v hL ha zero.2 hs
    have path (t : ℝ) : 4*z+v*t=v*t+4*z := by ring
    dsimp only at ray
    simp only [sub_zero,path] at ray
    change H 2 (v*2+4*z)-H 0 (4*z)=2*(v^2/2)-(∫ t in (0:ℝ)..2,(U t (v*t+4*z)-v)^2)/2+∫ t in (0:ℝ)..2,e t z at ray
    have floor := finite_HL_moving_birth_floor hl hh hv (y:=4*z) (abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩) lip osc
    rw [show 4*z+2*v=v*2+4*z by ring] at floor
    have endpoint := lower _ (loc 2 z two hz)
    change (∫ t in (0:ℝ)..2,(U t (v*t+4*z)-v)^2/2)≤_
    rw [intervalIntegral.integral_div]
    linarith only [ray,endpoint,floor]
  · intro t ht
    have R := finite_HL_true_residual_slice φ hφ p s x₀ r L t (v*t) 4 1 hL (pos t ht.1) (by norm_num)
      (fun z hz => cap t ht _ ⟨hl.trans (by linarith only [(loc t z ht hz).1]),(by linarith only [(loc t z ht hz).2,hh])⟩)
    simpa only [one_mul] using R
end KS.Stability
