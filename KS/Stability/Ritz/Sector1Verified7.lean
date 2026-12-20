import KS.Stability.Ritz.Sector1Data7
import KS.Stability.Ritz.FastStep
namespace KS.Stability.RitzSector1
set_option cbv.maxSteps 80000000
set_option maxHeartbeats 15000000
set_option maxRecDepth 200000
theorem verified56 : RitzState.scan affine 3584 block56 boundary57=some boundary56 := by rw [RitzState.scan_quick];decide +kernel
theorem verified57 : RitzState.scan affine 3648 block57 boundary58=some boundary57 := by rw [RitzState.scan_quick];decide +kernel
theorem verified58 : RitzState.scan affine 3712 block58 boundary59=some boundary58 := by rw [RitzState.scan_quick];decide +kernel
theorem verified59 : RitzState.scan affine 3776 block59 boundary60=some boundary59 := by rw [RitzState.scan_quick];decide +kernel
theorem verified60 : RitzState.scan affine 3840 block60 boundary61=some boundary60 := by rw [RitzState.scan_quick];decide +kernel
theorem verified61 : RitzState.scan affine 3904 block61 boundary62=some boundary61 := by rw [RitzState.scan_quick];decide +kernel
theorem verified62 : RitzState.scan affine 3968 block62 boundary63=some boundary62 := by rw [RitzState.scan_quick];decide +kernel
theorem verified63 : RitzState.scan affine 4032 block63 boundary64=some boundary63 := by rw [RitzState.scan_quick];decide +kernel

end KS.Stability.RitzSector1
