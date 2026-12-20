import KS.Stability.Ritz.Join
import KS.Stability.Ritz.Sector1Verified4
namespace KS.Stability.RitzSector1
open RitzState
def piece39 := block39
theorem certPiece39 : scan affine 2496 piece39 boundary40=some boundary39 := verified39
def piece38 := block38++piece39
theorem certPiece38 : scan affine 2432 piece38 boundary40=some boundary38 := by
  exact join_scan affine 2432 2496 block38 piece39 _ _ _ (by rfl) certPiece39 verified38
def piece37 := block37++piece38
theorem certPiece37 : scan affine 2368 piece37 boundary40=some boundary37 := by
  exact join_scan affine 2368 2432 block37 piece38 _ _ _ (by rfl) certPiece38 verified37
def piece36 := block36++piece37
theorem certPiece36 : scan affine 2304 piece36 boundary40=some boundary36 := by
  exact join_scan affine 2304 2368 block36 piece37 _ _ _ (by rfl) certPiece37 verified36
def piece35 := block35++piece36
theorem certPiece35 : scan affine 2240 piece35 boundary40=some boundary35 := by
  exact join_scan affine 2240 2304 block35 piece36 _ _ _ (by rfl) certPiece36 verified35
def piece34 := block34++piece35
theorem certPiece34 : scan affine 2176 piece34 boundary40=some boundary34 := by
  exact join_scan affine 2176 2240 block34 piece35 _ _ _ (by rfl) certPiece35 verified34
def piece33 := block33++piece34
theorem certPiece33 : scan affine 2112 piece33 boundary40=some boundary33 := by
  exact join_scan affine 2112 2176 block33 piece34 _ _ _ (by rfl) certPiece34 verified33
def piece32 := block32++piece33
theorem certPiece32 : scan affine 2048 piece32 boundary40=some boundary32 := by
  exact join_scan affine 2048 2112 block32 piece33 _ _ _ (by rfl) certPiece33 verified32
theorem lengthPiece32 : piece32.length=512 := by
  simp only [piece32,piece33,piece34,piece35,piece36,piece37,piece38,piece39,List.length_append]
  rfl
end KS.Stability.RitzSector1
