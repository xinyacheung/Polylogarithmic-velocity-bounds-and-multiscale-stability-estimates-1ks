import KS.Stability.Ritz.Sector0Data1
import KS.Stability.Ritz.FastStep
namespace KS.Stability.RitzSector0
set_option cbv.maxSteps 80000000
set_option maxHeartbeats 15000000
set_option maxRecDepth 200000
theorem verified8 : RitzState.scan affine 512 block8 boundary9=some boundary8 := by rw [RitzState.scan_quick];decide +kernel
theorem verified9 : RitzState.scan affine 576 block9 boundary10=some boundary9 := by rw [RitzState.scan_quick];decide +kernel
theorem verified10 : RitzState.scan affine 640 block10 boundary11=some boundary10 := by rw [RitzState.scan_quick];decide +kernel
theorem verified11 : RitzState.scan affine 704 block11 boundary12=some boundary11 := by rw [RitzState.scan_quick];decide +kernel
theorem verified12 : RitzState.scan affine 768 block12 boundary13=some boundary12 := by rw [RitzState.scan_quick];decide +kernel
theorem verified13 : RitzState.scan affine 832 block13 boundary14=some boundary13 := by rw [RitzState.scan_quick];decide +kernel
theorem verified14 : RitzState.scan affine 896 block14 boundary15=some boundary14 := by rw [RitzState.scan_quick];decide +kernel
theorem verified15 : RitzState.scan affine 960 block15 boundary16=some boundary15 := by rw [RitzState.scan_quick];decide +kernel

end KS.Stability.RitzSector0
