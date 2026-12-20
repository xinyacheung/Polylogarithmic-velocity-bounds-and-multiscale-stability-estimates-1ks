import KS.Stability.Ritz.ReadoutPhases1
import KS.Stability.Ritz.Sector0Data1
import KS.Stability.Ritz.Sector1Data1
import KS.Stability.Ritz.ReadoutPhases2
namespace KS.Stability.RitzReadoutData
set_option maxHeartbeats 60000000
set_option maxRecDepth 200000
theorem block8 : RitzReadoutMode.scan modes sqrt 512 RitzSector0.block8 RitzSector1.block8 phase8=some phase9 := by decide +kernel
theorem block9 : RitzReadoutMode.scan modes sqrt 576 RitzSector0.block9 RitzSector1.block9 phase9=some phase10 := by decide +kernel
theorem block10 : RitzReadoutMode.scan modes sqrt 640 RitzSector0.block10 RitzSector1.block10 phase10=some phase11 := by decide +kernel
theorem block11 : RitzReadoutMode.scan modes sqrt 704 RitzSector0.block11 RitzSector1.block11 phase11=some phase12 := by decide +kernel
theorem block12 : RitzReadoutMode.scan modes sqrt 768 RitzSector0.block12 RitzSector1.block12 phase12=some phase13 := by decide +kernel
theorem block13 : RitzReadoutMode.scan modes sqrt 832 RitzSector0.block13 RitzSector1.block13 phase13=some phase14 := by decide +kernel
theorem block14 : RitzReadoutMode.scan modes sqrt 896 RitzSector0.block14 RitzSector1.block14 phase14=some phase15 := by decide +kernel
theorem block15 : RitzReadoutMode.scan modes sqrt 960 RitzSector0.block15 RitzSector1.block15 phase15=some phase16 := by decide +kernel

end KS.Stability.RitzReadoutData
