import KS.Stability.Ritz.ReadoutPhases4
import KS.Stability.Ritz.Sector0Data4
import KS.Stability.Ritz.Sector1Data4
import KS.Stability.Ritz.ReadoutPhases5
namespace KS.Stability.RitzReadoutData
set_option maxHeartbeats 60000000
set_option maxRecDepth 200000
theorem block32 : RitzReadoutMode.scan modes sqrt 2048 RitzSector0.block32 RitzSector1.block32 phase32=some phase33 := by decide +kernel
theorem block33 : RitzReadoutMode.scan modes sqrt 2112 RitzSector0.block33 RitzSector1.block33 phase33=some phase34 := by decide +kernel
theorem block34 : RitzReadoutMode.scan modes sqrt 2176 RitzSector0.block34 RitzSector1.block34 phase34=some phase35 := by decide +kernel
theorem block35 : RitzReadoutMode.scan modes sqrt 2240 RitzSector0.block35 RitzSector1.block35 phase35=some phase36 := by decide +kernel
theorem block36 : RitzReadoutMode.scan modes sqrt 2304 RitzSector0.block36 RitzSector1.block36 phase36=some phase37 := by decide +kernel
theorem block37 : RitzReadoutMode.scan modes sqrt 2368 RitzSector0.block37 RitzSector1.block37 phase37=some phase38 := by decide +kernel
theorem block38 : RitzReadoutMode.scan modes sqrt 2432 RitzSector0.block38 RitzSector1.block38 phase38=some phase39 := by decide +kernel
theorem block39 : RitzReadoutMode.scan modes sqrt 2496 RitzSector0.block39 RitzSector1.block39 phase39=some phase40 := by decide +kernel

end KS.Stability.RitzReadoutData
