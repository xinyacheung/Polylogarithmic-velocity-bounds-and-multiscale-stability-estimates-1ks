import KS.Stability.Ritz.Sector0Data5
import KS.Stability.Ritz.FastStep
namespace KS.Stability.RitzSector0
set_option cbv.maxSteps 80000000
set_option maxHeartbeats 15000000
set_option maxRecDepth 200000
theorem verified40 : RitzState.scan affine 2560 block40 boundary41=some boundary40 := by rw [RitzState.scan_quick];decide +kernel
theorem verified41 : RitzState.scan affine 2624 block41 boundary42=some boundary41 := by rw [RitzState.scan_quick];decide +kernel
theorem verified42 : RitzState.scan affine 2688 block42 boundary43=some boundary42 := by rw [RitzState.scan_quick];decide +kernel
theorem verified43 : RitzState.scan affine 2752 block43 boundary44=some boundary43 := by rw [RitzState.scan_quick];decide +kernel
theorem verified44 : RitzState.scan affine 2816 block44 boundary45=some boundary44 := by rw [RitzState.scan_quick];decide +kernel
theorem verified45 : RitzState.scan affine 2880 block45 boundary46=some boundary45 := by rw [RitzState.scan_quick];decide +kernel
theorem verified46 : RitzState.scan affine 2944 block46 boundary47=some boundary46 := by rw [RitzState.scan_quick];decide +kernel
theorem verified47 : RitzState.scan affine 3008 block47 boundary48=some boundary47 := by rw [RitzState.scan_quick];decide +kernel

end KS.Stability.RitzSector0
