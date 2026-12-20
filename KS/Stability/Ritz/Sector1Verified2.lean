import KS.Stability.Ritz.Sector1Data2
import KS.Stability.Ritz.FastStep
namespace KS.Stability.RitzSector1
set_option cbv.maxSteps 80000000
set_option maxHeartbeats 15000000
set_option maxRecDepth 200000
theorem verified16 : RitzState.scan affine 1024 block16 boundary17=some boundary16 := by rw [RitzState.scan_quick];decide +kernel
theorem verified17 : RitzState.scan affine 1088 block17 boundary18=some boundary17 := by rw [RitzState.scan_quick];decide +kernel
theorem verified18 : RitzState.scan affine 1152 block18 boundary19=some boundary18 := by rw [RitzState.scan_quick];decide +kernel
theorem verified19 : RitzState.scan affine 1216 block19 boundary20=some boundary19 := by rw [RitzState.scan_quick];decide +kernel
theorem verified20 : RitzState.scan affine 1280 block20 boundary21=some boundary20 := by rw [RitzState.scan_quick];decide +kernel
theorem verified21 : RitzState.scan affine 1344 block21 boundary22=some boundary21 := by rw [RitzState.scan_quick];decide +kernel
theorem verified22 : RitzState.scan affine 1408 block22 boundary23=some boundary22 := by rw [RitzState.scan_quick];decide +kernel
theorem verified23 : RitzState.scan affine 1472 block23 boundary24=some boundary23 := by rw [RitzState.scan_quick];decide +kernel

end KS.Stability.RitzSector1
