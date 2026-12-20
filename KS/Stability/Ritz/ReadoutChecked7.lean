import KS.Stability.Ritz.ReadoutPhases7
import KS.Stability.Ritz.Sector0Data7
import KS.Stability.Ritz.Sector1Data7
namespace KS.Stability.RitzReadoutData
set_option maxHeartbeats 60000000
set_option maxRecDepth 200000
theorem block56 : RitzReadoutMode.scan modes sqrt 3584 RitzSector0.block56 RitzSector1.block56 phase56=some phase57 := by decide +kernel
theorem block57 : RitzReadoutMode.scan modes sqrt 3648 RitzSector0.block57 RitzSector1.block57 phase57=some phase58 := by decide +kernel
theorem block58 : RitzReadoutMode.scan modes sqrt 3712 RitzSector0.block58 RitzSector1.block58 phase58=some phase59 := by decide +kernel
theorem block59 : RitzReadoutMode.scan modes sqrt 3776 RitzSector0.block59 RitzSector1.block59 phase59=some phase60 := by decide +kernel
theorem block60 : RitzReadoutMode.scan modes sqrt 3840 RitzSector0.block60 RitzSector1.block60 phase60=some phase61 := by decide +kernel
theorem block61 : RitzReadoutMode.scan modes sqrt 3904 RitzSector0.block61 RitzSector1.block61 phase61=some phase62 := by decide +kernel
theorem block62 : RitzReadoutMode.scan modes sqrt 3968 RitzSector0.block62 RitzSector1.block62 phase62=some phase63 := by decide +kernel
theorem block63 : RitzReadoutMode.scan modes sqrt 4032 RitzSector0.block63 RitzSector1.block63 phase63=some phase64 := by decide +kernel

end KS.Stability.RitzReadoutData
