import KS.Stability.ShockProfiles.ShootingIntegerData
set_option cbv.maxSteps 50000000
namespace KS.Stability.ShotIntegerCertificate
open ShotIntBox
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
theorem checked12 (k : Fin 14) : rowCheck table e z 12 k.val=true := by
  fin_cases k <;> decide_cbv

end KS.Stability.ShotIntegerCertificate
