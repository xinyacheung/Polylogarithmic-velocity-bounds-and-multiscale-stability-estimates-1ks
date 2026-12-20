import KS.Stability.ShockProfiles.ShootingConcreteRoot
import KS.Stability.Ritz.BinnedRates
open Complex Metric Set
namespace KS.Stability.ShotIntegerCertificate
theorem ritz_tight_arg {p : ℝ×ℝ} (hp : p∈closedBall centerP (1/10^10:ℝ)) :
    (arg (10^14)).Holds (shotArg p) := by
  rw [mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq] at hp
  rcases hp with ⟨A,B⟩
  rw [abs_le] at A B
  constructor <;> change |(shotScale:ℝ)*_ - _|≤_
  · norm_num [shotScale,centerP,shotA,abs_le,arg,shotArg] at A ⊢
    constructor <;> linarith
  · norm_num [shotScale,centerP,shotB,abs_le,arg,shotArg] at B ⊢
    constructor <;> linarith
end KS.Stability.ShotIntegerCertificate
