import KS.Stability.Ritz.ReadoutPhases0
import KS.Stability.Ritz.Sector0Data0
import KS.Stability.Ritz.Sector1Data0
import KS.Stability.Ritz.ReadoutPhases1
namespace KS.Stability.RitzReadoutData
set_option maxHeartbeats 60000000
set_option maxRecDepth 200000
theorem block0 : RitzReadoutMode.scan modes sqrt 0 RitzSector0.block0 RitzSector1.block0 phase0=some phase1 := by decide +kernel
theorem block1 : RitzReadoutMode.scan modes sqrt 64 RitzSector0.block1 RitzSector1.block1 phase1=some phase2 := by decide +kernel
theorem block2 : RitzReadoutMode.scan modes sqrt 128 RitzSector0.block2 RitzSector1.block2 phase2=some phase3 := by decide +kernel
theorem block3 : RitzReadoutMode.scan modes sqrt 192 RitzSector0.block3 RitzSector1.block3 phase3=some phase4 := by decide +kernel
theorem block4 : RitzReadoutMode.scan modes sqrt 256 RitzSector0.block4 RitzSector1.block4 phase4=some phase5 := by decide +kernel
theorem block5 : RitzReadoutMode.scan modes sqrt 320 RitzSector0.block5 RitzSector1.block5 phase5=some phase6 := by decide +kernel
theorem block6 : RitzReadoutMode.scan modes sqrt 384 RitzSector0.block6 RitzSector1.block6 phase6=some phase7 := by decide +kernel
theorem block7 : RitzReadoutMode.scan modes sqrt 448 RitzSector0.block7 RitzSector1.block7 phase7=some phase8 := by decide +kernel

end KS.Stability.RitzReadoutData
