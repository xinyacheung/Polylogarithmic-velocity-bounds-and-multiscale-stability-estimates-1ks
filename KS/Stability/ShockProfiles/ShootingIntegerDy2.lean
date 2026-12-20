import KS.Stability.ShockProfiles.ShootingIntegerDomain
import KS.Stability.ShockProfiles.ShootingIntegerNear
set_option cbv.maxSteps 50000000
namespace KS.Stability.ShotIntegerCertificate
open ShotIntBox
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000
theorem closeDy2 : near (finSum 15 fun n=>diffJet table z (arg (10^18)) (dir false) 2 n.val).re (1425000000000000000000000) 50000000000000000000000=true := by decide_cbv

end KS.Stability.ShotIntegerCertificate
