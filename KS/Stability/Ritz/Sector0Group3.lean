import KS.Stability.Ritz.Join
import KS.Stability.Ritz.Sector0Verified3
namespace KS.Stability.RitzSector0
open RitzState
def piece31 := block31
theorem certPiece31 : scan affine 1984 piece31 boundary32=some boundary31 := verified31
def piece30 := block30++piece31
theorem certPiece30 : scan affine 1920 piece30 boundary32=some boundary30 := by
  exact join_scan affine 1920 1984 block30 piece31 _ _ _ (by rfl) certPiece31 verified30
def piece29 := block29++piece30
theorem certPiece29 : scan affine 1856 piece29 boundary32=some boundary29 := by
  exact join_scan affine 1856 1920 block29 piece30 _ _ _ (by rfl) certPiece30 verified29
def piece28 := block28++piece29
theorem certPiece28 : scan affine 1792 piece28 boundary32=some boundary28 := by
  exact join_scan affine 1792 1856 block28 piece29 _ _ _ (by rfl) certPiece29 verified28
def piece27 := block27++piece28
theorem certPiece27 : scan affine 1728 piece27 boundary32=some boundary27 := by
  exact join_scan affine 1728 1792 block27 piece28 _ _ _ (by rfl) certPiece28 verified27
def piece26 := block26++piece27
theorem certPiece26 : scan affine 1664 piece26 boundary32=some boundary26 := by
  exact join_scan affine 1664 1728 block26 piece27 _ _ _ (by rfl) certPiece27 verified26
def piece25 := block25++piece26
theorem certPiece25 : scan affine 1600 piece25 boundary32=some boundary25 := by
  exact join_scan affine 1600 1664 block25 piece26 _ _ _ (by rfl) certPiece26 verified25
def piece24 := block24++piece25
theorem certPiece24 : scan affine 1536 piece24 boundary32=some boundary24 := by
  exact join_scan affine 1536 1600 block24 piece25 _ _ _ (by rfl) certPiece25 verified24
theorem lengthPiece24 : piece24.length=512 := by
  simp only [piece24,piece25,piece26,piece27,piece28,piece29,piece30,piece31,List.length_append]
  rfl
end KS.Stability.RitzSector0
