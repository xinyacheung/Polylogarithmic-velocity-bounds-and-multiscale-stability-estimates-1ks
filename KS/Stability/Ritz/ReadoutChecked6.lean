import KS.Stability.Ritz.ReadoutPhases6
import KS.Stability.Ritz.Sector0Data6
import KS.Stability.Ritz.Sector1Data6
import KS.Stability.Ritz.ReadoutPhases7
namespace KS.Stability.RitzReadoutData
set_option maxHeartbeats 60000000
set_option maxRecDepth 200000
theorem block48 : RitzReadoutMode.scan modes sqrt 3072 RitzSector0.block48 RitzSector1.block48 phase48=some phase49 := by decide +kernel
theorem block49 : RitzReadoutMode.scan modes sqrt 3136 RitzSector0.block49 RitzSector1.block49 phase49=some phase50 := by decide +kernel
theorem block50 : RitzReadoutMode.scan modes sqrt 3200 RitzSector0.block50 RitzSector1.block50 phase50=some phase51 := by decide +kernel
theorem block51 : RitzReadoutMode.scan modes sqrt 3264 RitzSector0.block51 RitzSector1.block51 phase51=some phase52 := by decide +kernel
theorem block52 : RitzReadoutMode.scan modes sqrt 3328 RitzSector0.block52 RitzSector1.block52 phase52=some phase53 := by decide +kernel
theorem block53 : RitzReadoutMode.scan modes sqrt 3392 RitzSector0.block53 RitzSector1.block53 phase53=some phase54 := by decide +kernel
theorem block54 : RitzReadoutMode.scan modes sqrt 3456 RitzSector0.block54 RitzSector1.block54 phase54=some phase55 := by decide +kernel
theorem block55 : RitzReadoutMode.scan modes sqrt 3520 RitzSector0.block55 RitzSector1.block55 phase55=some phase56 := by decide +kernel

end KS.Stability.RitzReadoutData
