import KS.Stability.Ritz.ReadoutPhases3
import KS.Stability.Ritz.Sector0Data3
import KS.Stability.Ritz.Sector1Data3
import KS.Stability.Ritz.ReadoutPhases4
namespace KS.Stability.RitzReadoutData
set_option maxHeartbeats 60000000
set_option maxRecDepth 200000
theorem block24 : RitzReadoutMode.scan modes sqrt 1536 RitzSector0.block24 RitzSector1.block24 phase24=some phase25 := by decide +kernel
theorem block25 : RitzReadoutMode.scan modes sqrt 1600 RitzSector0.block25 RitzSector1.block25 phase25=some phase26 := by decide +kernel
theorem block26 : RitzReadoutMode.scan modes sqrt 1664 RitzSector0.block26 RitzSector1.block26 phase26=some phase27 := by decide +kernel
theorem block27 : RitzReadoutMode.scan modes sqrt 1728 RitzSector0.block27 RitzSector1.block27 phase27=some phase28 := by decide +kernel
theorem block28 : RitzReadoutMode.scan modes sqrt 1792 RitzSector0.block28 RitzSector1.block28 phase28=some phase29 := by decide +kernel
theorem block29 : RitzReadoutMode.scan modes sqrt 1856 RitzSector0.block29 RitzSector1.block29 phase29=some phase30 := by decide +kernel
theorem block30 : RitzReadoutMode.scan modes sqrt 1920 RitzSector0.block30 RitzSector1.block30 phase30=some phase31 := by decide +kernel
theorem block31 : RitzReadoutMode.scan modes sqrt 1984 RitzSector0.block31 RitzSector1.block31 phase31=some phase32 := by decide +kernel

end KS.Stability.RitzReadoutData
