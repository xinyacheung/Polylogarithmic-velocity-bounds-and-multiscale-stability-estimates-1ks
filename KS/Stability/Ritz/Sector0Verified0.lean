import KS.Stability.Ritz.Sector0Data0
import KS.Stability.Ritz.FastStep
namespace KS.Stability.RitzSector0
set_option cbv.maxSteps 80000000
set_option maxHeartbeats 15000000
set_option maxRecDepth 200000
theorem verified0 : RitzState.scan affine 0 block0 boundary1=some boundary0 := by rw [RitzState.scan_quick];decide +kernel
theorem verified1 : RitzState.scan affine 64 block1 boundary2=some boundary1 := by rw [RitzState.scan_quick];decide +kernel
theorem verified2 : RitzState.scan affine 128 block2 boundary3=some boundary2 := by rw [RitzState.scan_quick];decide +kernel
theorem verified3 : RitzState.scan affine 192 block3 boundary4=some boundary3 := by rw [RitzState.scan_quick];decide +kernel
theorem verified4 : RitzState.scan affine 256 block4 boundary5=some boundary4 := by rw [RitzState.scan_quick];decide +kernel
theorem verified5 : RitzState.scan affine 320 block5 boundary6=some boundary5 := by rw [RitzState.scan_quick];decide +kernel
theorem verified6 : RitzState.scan affine 384 block6 boundary7=some boundary6 := by rw [RitzState.scan_quick];decide +kernel
theorem verified7 : RitzState.scan affine 448 block7 boundary8=some boundary7 := by rw [RitzState.scan_quick];decide +kernel

end KS.Stability.RitzSector0
