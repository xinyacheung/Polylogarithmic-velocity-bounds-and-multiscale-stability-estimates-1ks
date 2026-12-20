import KS.Stability.Ritz.Sector1Data4
import KS.Stability.Ritz.FastStep
namespace KS.Stability.RitzSector1
set_option cbv.maxSteps 80000000
set_option maxHeartbeats 15000000
set_option maxRecDepth 200000
theorem verified32 : RitzState.scan affine 2048 block32 boundary33=some boundary32 := by rw [RitzState.scan_quick];decide +kernel
theorem verified33 : RitzState.scan affine 2112 block33 boundary34=some boundary33 := by rw [RitzState.scan_quick];decide +kernel
theorem verified34 : RitzState.scan affine 2176 block34 boundary35=some boundary34 := by rw [RitzState.scan_quick];decide +kernel
theorem verified35 : RitzState.scan affine 2240 block35 boundary36=some boundary35 := by rw [RitzState.scan_quick];decide +kernel
theorem verified36 : RitzState.scan affine 2304 block36 boundary37=some boundary36 := by rw [RitzState.scan_quick];decide +kernel
theorem verified37 : RitzState.scan affine 2368 block37 boundary38=some boundary37 := by rw [RitzState.scan_quick];decide +kernel
theorem verified38 : RitzState.scan affine 2432 block38 boundary39=some boundary38 := by rw [RitzState.scan_quick];decide +kernel
theorem verified39 : RitzState.scan affine 2496 block39 boundary40=some boundary39 := by rw [RitzState.scan_quick];decide +kernel

end KS.Stability.RitzSector1
