import KS.Stability.SeparatedScales.PolylogPhysicalFirstCrossing
import KS.Stability.SeparatedScales.PolylogPhysicalStripCap
open Set Real MeasureTheory
open scoped NNReal
namespace KS.Stability
/-- Uniform slope-ball background for the actual root observer, consuming
the genuine quantified unit mass conclusion. The terminal time is
chosen after every constant, including the additive shift in the clock. -/
theorem polylog_root_background (R : ℝ≥0)
    (first : ∀ E : ℝ,0≤E → ∃ D : ℝ,0<D ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (M T : ℝ),8≤M → Real.log (2+M*T)≤M^(1/32:ℝ) →
      (∀ s∈Icc (1:ℝ) T,∀ x,|physicalKSHeightSlope φ hφ s x|≤M) →
      (∀ s∈Icc (2:ℝ) 4,∀ x,|physicalKSHeightSlope φ hφ s x|≤E) →
      ∀ t∈Icc (7/2:ℝ) T,∀ x,(∫ y in x-1..x+1,(physicalKSHeightSlope φ hφ t y)^2)≤(D*M^(599/1500:ℝ))^5) :
    ∃ A : ℝ,0≤A ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ),‖h1D1 φ‖≤(R:ℝ) →
      ∀ δ H : ℝ≥0,0<δ → δ≤1 → ∃ M : ℝ,1≤M ∧ M≤A*(1+Real.log (2+((δ:ℝ)+H.val)))^(32:ℝ) ∧
        ∀ s∈Icc (2+(δ:ℝ)) (2+(δ:ℝ)+H.val),∀ x,|physicalKSHeightSlope φ hφ s x|≤M := by
  obtain ⟨E,ep,early⟩ := polylog_physical_strip_cap R 4 (by norm_num)
  obtain ⟨D,dp,mass⟩ := first E ep
  obtain ⟨C,c1,rule⟩ := polylog_physical_first_crossing D E 8 dp
  refine ⟨C*2^32,by positivity,?_⟩
  intro φ hφ rad δ H _ _
  let Y : ℝ := (δ:ℝ)+H.val
  let T : ℝ≥0 := 2+δ+H
  have eqT : (T:ℝ)=2+Y := by dsimp [T,Y];ring
  have yp : 0≤Y := add_nonneg δ.2 H.2
  have T1 : (1:ℝ)≤T := by rw [eqT];linarith
  obtain ⟨B,_,cap⟩ := polylog_physical_strip_cap R T (by exact_mod_cast T1)
  have init := early φ hφ rad
  obtain ⟨M,one,fee,major⟩ := rule φ hφ T T.2 ⟨B,cap φ hφ rad⟩ init (by
    intro M m8 m1 log all t ht x
    exact mass φ hφ M T m8 log all (fun s hs => init s ⟨by linarith only [hs.1],hs.2⟩) t ht x)
  refine ⟨M,one,?_,?_⟩
  · have Z : 0<2+Y := by linarith
    have lg := Real.log_le_log (show 0<2+(T:ℝ) by positivity) (show 2+(T:ℝ)≤(2+Y)^2 by rw [eqT];nlinarith only [sq_nonneg Y,yp])
    rw [Real.log_pow] at lg
    have large : 1+Real.log (2+(T:ℝ))≤2*(1+Real.log (2+Y)) := by push_cast at lg;linarith
    have pos := Real.log_nonneg (show 1≤2+(T:ℝ) by linarith only [T1])
    have h := pow_le_pow_left₀ (by linarith only [pos]) large 32
    rw [mul_pow] at h
    change M≤C*2^32*(1+Real.log (2+Y))^(32:ℝ)
    rw [show (32:ℝ)=((32:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    simpa only [mul_assoc] using fee.trans (mul_le_mul_of_nonneg_left h (zero_le_one.trans c1))
  · intro s hs
    have d0 : 0≤(δ:ℝ) := δ.2
    apply major s ⟨by linarith only [hs.1,d0],?_⟩
    rw [eqT]; dsimp only [Y];linarith only [hs.2]

end KS.Stability
