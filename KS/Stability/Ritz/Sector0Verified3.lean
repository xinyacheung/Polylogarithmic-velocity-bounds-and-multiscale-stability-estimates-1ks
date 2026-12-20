import KS.Stability.Ritz.Sector0Data3
import KS.Stability.Ritz.FastStep
namespace KS.Stability.RitzSector0
set_option cbv.maxSteps 80000000
set_option maxHeartbeats 15000000
set_option maxRecDepth 200000
theorem verified24 : RitzState.scan affine 1536 block24 boundary25=some boundary24 := by rw [RitzState.scan_quick];decide +kernel
theorem verified25 : RitzState.scan affine 1600 block25 boundary26=some boundary25 := by rw [RitzState.scan_quick];decide +kernel
theorem verified26 : RitzState.scan affine 1664 block26 boundary27=some boundary26 := by rw [RitzState.scan_quick];decide +kernel
theorem verified27 : RitzState.scan affine 1728 block27 boundary28=some boundary27 := by rw [RitzState.scan_quick];decide +kernel
theorem verified28 : RitzState.scan affine 1792 block28 boundary29=some boundary28 := by rw [RitzState.scan_quick];decide +kernel
theorem verified29 : RitzState.scan affine 1856 block29 boundary30=some boundary29 := by rw [RitzState.scan_quick];decide +kernel
theorem verified30 : RitzState.scan affine 1920 block30 boundary31=some boundary30 := by rw [RitzState.scan_quick];decide +kernel
theorem verified31 : RitzState.scan affine 1984 block31 boundary32=some boundary31 := by rw [RitzState.scan_quick];decide +kernel

end KS.Stability.RitzSector0
