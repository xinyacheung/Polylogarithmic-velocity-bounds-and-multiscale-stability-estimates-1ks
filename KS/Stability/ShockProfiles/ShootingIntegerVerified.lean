import KS.Stability.ShockProfiles.ShootingIntegerCheck00
import KS.Stability.ShockProfiles.ShootingIntegerCheck01
import KS.Stability.ShockProfiles.ShootingIntegerCheck02
import KS.Stability.ShockProfiles.ShootingIntegerCheck03
import KS.Stability.ShockProfiles.ShootingIntegerCheck04
import KS.Stability.ShockProfiles.ShootingIntegerCheck05
import KS.Stability.ShockProfiles.ShootingIntegerCheck06
import KS.Stability.ShockProfiles.ShootingIntegerCheck07
import KS.Stability.ShockProfiles.ShootingIntegerCheck08
import KS.Stability.ShockProfiles.ShootingIntegerCheck09
import KS.Stability.ShockProfiles.ShootingIntegerCheck10
import KS.Stability.ShockProfiles.ShootingIntegerCheck11
import KS.Stability.ShockProfiles.ShootingIntegerCheck12
import KS.Stability.ShockProfiles.ShootingIntegerCheck13
import KS.Stability.ShockProfiles.ShootingIntegerCheck14
namespace KS.Stability.ShotIntegerCertificate
open ShotIntBox
theorem checked (n : ℕ) (hn : n<15) (k : Fin (n+2)) : rowCheck table e z n k.val=true := by
  interval_cases n
  · exact checked0 k
  · exact checked1 k
  · exact checked2 k
  · exact checked3 k
  · exact checked4 k
  · exact checked5 k
  · exact checked6 k
  · exact checked7 k
  · exact checked8 k
  · exact checked9 k
  · exact checked10 k
  · exact checked11 k
  · exact checked12 k
  · exact checked13 k
  · exact checked14 k
theorem enclosed {ε : ℝ} {v : ℂ} (he : e.Holds ε) (hz : z.Holds v) :
    ∀ n<15,∀ k : Fin (n+2),(table n k.val).Holds (shockCoefficients ε v n k) :=
  holds_checked_table he hz table 15 checked

end KS.Stability.ShotIntegerCertificate
