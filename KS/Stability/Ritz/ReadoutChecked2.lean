import KS.Stability.Ritz.ReadoutPhases2
import KS.Stability.Ritz.Sector0Data2
import KS.Stability.Ritz.Sector1Data2
import KS.Stability.Ritz.ReadoutPhases3
namespace KS.Stability.RitzReadoutData
set_option maxHeartbeats 60000000
set_option maxRecDepth 200000
theorem block16 : RitzReadoutMode.scan modes sqrt 1024 RitzSector0.block16 RitzSector1.block16 phase16=some phase17 := by decide +kernel
theorem block17 : RitzReadoutMode.scan modes sqrt 1088 RitzSector0.block17 RitzSector1.block17 phase17=some phase18 := by decide +kernel
theorem block18 : RitzReadoutMode.scan modes sqrt 1152 RitzSector0.block18 RitzSector1.block18 phase18=some phase19 := by decide +kernel
theorem block19 : RitzReadoutMode.scan modes sqrt 1216 RitzSector0.block19 RitzSector1.block19 phase19=some phase20 := by decide +kernel
theorem block20 : RitzReadoutMode.scan modes sqrt 1280 RitzSector0.block20 RitzSector1.block20 phase20=some phase21 := by decide +kernel
theorem block21 : RitzReadoutMode.scan modes sqrt 1344 RitzSector0.block21 RitzSector1.block21 phase21=some phase22 := by decide +kernel
theorem block22 : RitzReadoutMode.scan modes sqrt 1408 RitzSector0.block22 RitzSector1.block22 phase22=some phase23 := by decide +kernel
theorem block23 : RitzReadoutMode.scan modes sqrt 1472 RitzSector0.block23 RitzSector1.block23 phase23=some phase24 := by decide +kernel

end KS.Stability.RitzReadoutData
