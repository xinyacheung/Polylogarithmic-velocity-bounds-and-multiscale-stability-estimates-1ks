import KS.Stability.Localization.BandSupBound
import Mathlib.Algebra.Order.Archimedean.Basic
open Set
namespace KS.Stability
/-- Each positive genuine displacement occupies an admissible dyadic
band in the exact square-root parametrization of the Gram rows. -/
theorem local_dyadic_representative {k : ℝ} (kp : 0<k) :
    ∃ i : ℤ,((Real.sqrt 2)^i)^2≤k ∧ k≤2*((Real.sqrt 2)^i)^2 := by
  obtain ⟨i,l,r⟩ := exists_mem_Ico_zpow kp (by norm_num : (1:ℝ)<2)
  have E : ((Real.sqrt 2)^i)^2=(2:ℝ)^i := by rw [sq,←mul_zpow,←sq,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  change k<(2:ℝ)^(i+1) at r
  rw [zpow_add_one₀ (by norm_num : (2:ℝ)≠0)] at r
  refine ⟨i,?_,?_⟩
  · rw [E]; exact l
  · rw [E,mul_comm]; exact r.le
end KS.Stability