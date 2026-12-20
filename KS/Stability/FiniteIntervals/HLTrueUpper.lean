import KS.Stability.FiniteIntervals.HLTrueResidualSlice
import KS.Stability.FiniteIntervals.HLTrueRaySegment
import KS.Stability.FiniteIntervals.HLRayAverage
import KS.Stability.FiniteIntervals.ProtectedHLMinimum
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
set_option maxHeartbeats 850000
/-- Upper comparison with the actual restricted two-unit Hopf–Lax value,
using only the normalized slope of this solution inside the physical box. -/
theorem finite_HL_true_upper (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p s x₀ r L a l h x δ M : ℝ) (hL : 0<L) (ha : a<0) (hs : 0<s+r^4*(L*a)) (hδ : 0<δ)
    (hM : 0≤M) (hx : x∈Ioo (l+4*M+δ) (h-4*M-δ))
    (cap : ∀ t∈Icc (0:ℝ) 2,∀ w∈Icc l h, |finiteProtectedHLSlowVelocity φ hφ p s x₀ r L t w|≤M) :
    let H := finiteProtectedHLSlowHeight φ hφ p s x₀ r L
    H 2 x-finiteProtectedHLValue (H 0) l h 2 x ≤
      2*M*δ+2*((L^3)⁻¹*(M*rayKernelCost 3/δ^3)+(r^2/L)*(M*rayKernelCost 1/δ)) := by
  intro H
  let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L
  have pos (t : ℝ) (ht : 0≤t) : 0<s+r^4*(L*t) := by
    apply hs.trans_le; gcongr; exact ha.le.trans ht
  have lip (t : ℝ) (ht : t∈Icc (0:ℝ) 2) (u : ℝ) (hu : u∈Icc l h) (w : ℝ) (hw : w∈Icc l h) :
      |H t u-H t w|≤M*|u-w| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hasDerivAt_finiteProtectedHLSlowHeight_space φ hφ (p := p) (x₀ := x₀)
        hL (pos t ht.1) z).hasDerivWithinAt)
      (fun z hz => by simpa only [Real.norm_eq_abs] using cap t ht z hz) (convex_Icc l h) hw hu
  have ht0 : (0:ℝ)∈Icc 0 2 := by constructor <;> norm_num
  have ht2 : (2:ℝ)∈Icc 0 2 := by constructor <;> norm_num
  have hxI : x∈Icc l h := ⟨by linarith only [hx.1,hM,hδ],by linarith only [hx.2,hM,hδ]⟩
  obtain ⟨y,hy,minim,he,_⟩ := finiteProtectedHLValue_attained (by norm_num : (0:ℝ)<2) hM hxI (lip 0 ht0)
  obtain ⟨_,_,near⟩ := finiteProtectedHL_minimizer_lock (by norm_num : (0:ℝ)<2) hM
    (show x∈Ioo (l+2*2*M) (h-2*2*M) from ⟨by linarith only [hx.1,hδ],by linarith only [hx.2,hδ]⟩)
    (lip 0 ht0) (fun z _ => hasDerivAt_finiteProtectedHLSlowHeight_space φ hφ hL (pos 0 le_rfl) z)
    (fun z hz => cap 0 ht0 z (mem_Icc_of_Ioo hz)) hy minim
  let v := (x-y)/2
  let c := fun t => y+v*t
  have c0 : c 0=y := by simp [c]
  have c2 : c 2=x := by dsimp [c,v]; ring
  have domain (t : ℝ) (ht : t∈Icc (0:ℝ) 2) (z : ℝ) (hz : z∈Icc (-1:ℝ) 1) : c t+δ*z∈Icc l h := by
    have d := abs_le.mp near
    have f : c t-x=(1-t/2)*(y-x) := by dsimp [c,v]; ring
    have b : |c t-x|≤2*M := by
      rw [f,abs_mul,abs_of_nonneg (by linarith only [ht.2] : 0≤1-t/2)]
      exact (mul_le_mul_of_nonneg_right (by linarith only [ht.1] : 1-t/2≤1) (abs_nonneg _)).trans (by simpa using near)
    have dz := mul_le_mul_of_nonneg_left hz.2 hδ.le
    have ez := mul_le_mul_of_nonneg_left hz.1 hδ.le
    exact ⟨by linarith only [hx.1,(abs_le.mp b).1,ez,hM],by linarith only [hx.2,(abs_le.mp b).2,dz,hM]⟩
  let pair := fun z : ℝ × ℝ => (s+r^4*(L*z.1),x₀+r*(L*(c z.1+δ*z.2))+p*((s+r^4*(L*z.1))-s))
  let e := fun t z => r^6*physicalKSHeightLinearTerm φ hφ (pair (t,z)).1 (pair (t,z)).2
  have cp : Continuous pair := by dsimp [pair,c]; fun_prop
  have ce : ContinuousOn (Function.uncurry e) (Icc (0:ℝ) 2 ×ˢ Icc (-1:ℝ) 1) :=
    (continuousOn_const (c := r^6)).mul ((physicalKSHeightLinearTerm_continuousOn_positive φ hφ).comp (f := pair) cp.continuousOn
      (fun z hz => ⟨pos z.1 hz.1.1,mem_univ _⟩))
  have bound (z : ℝ) (hz : z∈Icc (-1:ℝ) 1) : H 2 x-H 0 y≤2*(v^2/2)+2*M*δ+∫ t in (0:ℝ)..2,e t z := by
    have R := finite_HL_ray_segment φ hφ p s x₀ r L a 0 2 (y+δ*z) v hL ha (by norm_num) hs
    have path (t : ℝ) : y+δ*z+v*t=c t+δ*z := by dsimp [c]; ring
    try dsimp only at R
    simp only [sub_zero,path,c2] at R
    have A := lip 0 ht0 (y+δ*z) (c0 ▸ domain 0 ht0 z hz) y hy
    have B := lip 2 ht2 (x+δ*z) (c2 ▸ domain 2 ht2 z hz) x hxI
    have sz : |δ*z|≤δ := by
      rw [abs_mul,abs_of_pos hδ]; simpa using mul_le_mul_of_nonneg_left (abs_le.mpr hz) hδ.le
    simp only [add_sub_cancel_left] at A B
    have aa := (le_abs_self _).trans (A.trans (mul_le_mul_of_nonneg_left sz hM))
    have bb := (neg_le_abs _).trans (B.trans (mul_le_mul_of_nonneg_left sz hM))
    change H 2 (x+δ*z)-H 0 (y+δ*z)≤2*(v^2/2)+∫ t in (0:ℝ)..2,e t z at R
    linarith only [R,aa,bb]
  have Q := ray_average (by norm_num : (0:ℝ)≤2) e ce bound
    (fun t ht => finite_HL_true_residual_slice φ hφ p s x₀ r L t (c t) δ M hL (pos t ht.1) hδ
      (fun z hz => cap t ht _ (domain t ht z hz)))
  rw [he]
  change H 2 x-(H 0 y+(x-y)^2/(2*2))≤_
  dsimp only [v] at Q
  linarith only [Q]
end KS.Stability