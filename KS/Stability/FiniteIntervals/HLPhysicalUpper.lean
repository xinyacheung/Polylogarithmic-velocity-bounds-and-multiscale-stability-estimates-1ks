import KS.Stability.FiniteIntervals.HLTrueUpperRate
import KS.Stability.FiniteIntervals.HLTrueRescale
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Upper comparison in the original physical coordinates and the original
Galilean gauge. All slope assumptions concern only the specified true box. -/
theorem finite_HL_physical_upper (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p s x₀ r L l h x M : ℝ) (hr : 0<r) (hr₁ : r≤1) (hL : 1≤L) (hs : 0<s)
    (hM : 0≤M) (hx : x∈Ioo (l+4*M+1) (h-4*M-1))
    (cap : ∀ t∈Icc (0:ℝ) 2,∀ w∈Icc l h,
      |r^3*physicalKSGalileanVelocity φ hφ p s (s+r^4*(L*t)) (x₀+r*(L*w))|≤M) :
    let X := fun z => x₀+r*(L*z)
    let ell := r^4*(L*2)
    let H := physicalKSGalileanHeight φ hφ p s
    H (s+ell) (X x)-finiteProtectedHLValue (H s) (X l) (X h) ell (X x) ≤
      (2*M*(1+rayKernelCost 3+rayKernelCost 1))*Real.sqrt L/r^2 := by
  intro X ell H
  have lp : 0<L := zero_lt_one.trans_le hL
  let a := -(s/(2*r^4*L))
  have an : a<0 := neg_neg_of_pos (div_pos hs (by positivity))
  have span : s+r^4*(L*a)=s/2 := by dsimp [a]; field_simp [hr.ne',lp.ne']; ring
  have ap : 0<s+r^4*(L*a) := by rw [span]; exact half_pos hs
  have P := finite_HL_true_upper_rate φ hφ p s x₀ r L a l h x M hL (by rwa [abs_of_pos hr]) an ap hM hx cap
  have Ch : Continuous (H s) := continuous_iff_continuousAt.mpr (fun z =>
    (hasDerivAt_physicalKSGalileanHeight_space φ hφ p s s z hs).continuousAt)
  have lh : l≤h := by linarith only [hx.1,hx.2,hM]
  have Q := finite_HL_value_rescale (H s) Ch x₀ r L 2 l h x hr lp (by norm_num) lh
  dsimp only [finiteProtectedHLSlowHeight,mul_zero,add_zero] at P
  change _=(r^2/L)*finiteProtectedHLValue (H s) (X l) (X h) ell (X x) at Q
  have birth : finiteProtectedHLSlowHeight φ hφ p s x₀ r L 0=(fun z => (r^2/L)*H s (X z)) := by
    funext z; simp only [finiteProtectedHLSlowHeight,mul_zero,add_zero,H,X]
  rw [birth,Q,←mul_sub] at P
  let K := 2*M*(1+rayKernelCost 3+rayKernelCost 1)
  have rp : 0<r^2/L := div_pos (sq_pos_of_pos hr) lp
  have bound : H (s+ell) (X x)-finiteProtectedHLValue (H s) (X l) (X h) ell (X x) ≤ (K/Real.sqrt L)/(r^2/L) := by
    apply (le_div_iff₀ rp).mpr
    rw [mul_comm]; exact P
  have b : 0<Real.sqrt L := Real.sqrt_pos.mpr lp
  have root := Real.sq_sqrt lp.le
  calc
    _ ≤ (K/Real.sqrt L)/(r^2/L) := bound
    _ = K*Real.sqrt L/r^2 := by
      field_simp [hr.ne',lp.ne',b.ne']
      nlinarith only [congrArg (fun z : ℝ => K*z) root]
end KS.Stability