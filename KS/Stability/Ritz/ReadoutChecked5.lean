import KS.Stability.Ritz.ReadoutPhases5
import KS.Stability.Ritz.Sector0Data5
import KS.Stability.Ritz.Sector1Data5
import KS.Stability.Ritz.ReadoutPhases6
namespace KS.Stability.RitzReadoutData
set_option maxHeartbeats 60000000
set_option maxRecDepth 200000
theorem block40 : RitzReadoutMode.scan modes sqrt 2560 RitzSector0.block40 RitzSector1.block40 phase40=some phase41 := by decide +kernel
theorem block41 : RitzReadoutMode.scan modes sqrt 2624 RitzSector0.block41 RitzSector1.block41 phase41=some phase42 := by decide +kernel
theorem block42 : RitzReadoutMode.scan modes sqrt 2688 RitzSector0.block42 RitzSector1.block42 phase42=some phase43 := by decide +kernel
theorem block43 : RitzReadoutMode.scan modes sqrt 2752 RitzSector0.block43 RitzSector1.block43 phase43=some phase44 := by decide +kernel
theorem block44 : RitzReadoutMode.scan modes sqrt 2816 RitzSector0.block44 RitzSector1.block44 phase44=some phase45 := by decide +kernel
theorem block45 : RitzReadoutMode.scan modes sqrt 2880 RitzSector0.block45 RitzSector1.block45 phase45=some phase46 := by decide +kernel
theorem block46 : RitzReadoutMode.scan modes sqrt 2944 RitzSector0.block46 RitzSector1.block46 phase46=some phase47 := by decide +kernel
theorem block47 : RitzReadoutMode.scan modes sqrt 3008 RitzSector0.block47 RitzSector1.block47 phase47=some phase48 := by decide +kernel

end KS.Stability.RitzReadoutData
