import KS.Stability.ShockProfiles.ShootingCheckedRoot
import KS.Stability.ShockProfiles.ShootingIntegerVerified
import KS.Stability.ShockProfiles.ShootingIntegerV0
import KS.Stability.ShockProfiles.ShootingIntegerV2
import KS.Stability.ShockProfiles.ShootingIntegerDx0
import KS.Stability.ShockProfiles.ShootingIntegerDy0
import KS.Stability.ShockProfiles.ShootingIntegerDx2
import KS.Stability.ShockProfiles.ShootingIntegerDy2
import KS.Stability.ShockProfiles.ShootingTail16
open Complex Set Metric
namespace KS.Stability.ShotIntegerCertificate
open ShotIntBox
theorem actual_shooting_root {ε : ℝ} (ep : 0≤ε) (small : ε≤1/10^19) :
    ∃ r : ℝ,99/100≤r ∧ r≤1 ∧ r^3+ε*r=1 ∧
    let u : ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    ∃ p∈closedBall centerP (1/10^10:ℝ),shotFull ε u 0 p=1 ∧ shotFull ε u 2 p=0 :=
  shooting_root_of_checks ep small checked closeV0 closeV2 closeDx0 closeDy0 closeDx2 closeDy2

end KS.Stability.ShotIntegerCertificate
