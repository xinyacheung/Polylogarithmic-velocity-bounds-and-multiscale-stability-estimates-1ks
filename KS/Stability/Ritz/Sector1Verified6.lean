import KS.Stability.Ritz.Sector1Data6
import KS.Stability.Ritz.FastStep
namespace KS.Stability.RitzSector1
set_option cbv.maxSteps 80000000
set_option maxHeartbeats 15000000
set_option maxRecDepth 200000
theorem verified48 : RitzState.scan affine 3072 block48 boundary49=some boundary48 := by rw [RitzState.scan_quick];decide +kernel
theorem verified49 : RitzState.scan affine 3136 block49 boundary50=some boundary49 := by rw [RitzState.scan_quick];decide +kernel
theorem verified50 : RitzState.scan affine 3200 block50 boundary51=some boundary50 := by rw [RitzState.scan_quick];decide +kernel
theorem verified51 : RitzState.scan affine 3264 block51 boundary52=some boundary51 := by rw [RitzState.scan_quick];decide +kernel
theorem verified52 : RitzState.scan affine 3328 block52 boundary53=some boundary52 := by rw [RitzState.scan_quick];decide +kernel
theorem verified53 : RitzState.scan affine 3392 block53 boundary54=some boundary53 := by rw [RitzState.scan_quick];decide +kernel
theorem verified54 : RitzState.scan affine 3456 block54 boundary55=some boundary54 := by rw [RitzState.scan_quick];decide +kernel
theorem verified55 : RitzState.scan affine 3520 block55 boundary56=some boundary55 := by rw [RitzState.scan_quick];decide +kernel

end KS.Stability.RitzSector1
