import KS.Stability.ShockProfiles.ShootingIntegerDomain
import KS.Stability.ShockProfiles.ShootingIntegerNear
set_option cbv.maxSteps 50000000
namespace KS.Stability.ShotIntegerCertificate
open ShotIntBox
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000
theorem closeV0 : near (finSum 15 fun n=>jet table z (arg 0) 0 n.val).re (1000000000000000000000000) 1000000000000=true := by decide_cbv

end KS.Stability.ShotIntegerCertificate
