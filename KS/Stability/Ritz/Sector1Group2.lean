import KS.Stability.Ritz.Join
import KS.Stability.Ritz.Sector1Verified2
namespace KS.Stability.RitzSector1
open RitzState
def piece23 := block23
theorem certPiece23 : scan affine 1472 piece23 boundary24=some boundary23 := verified23
def piece22 := block22++piece23
theorem certPiece22 : scan affine 1408 piece22 boundary24=some boundary22 := by
  exact join_scan affine 1408 1472 block22 piece23 _ _ _ (by rfl) certPiece23 verified22
def piece21 := block21++piece22
theorem certPiece21 : scan affine 1344 piece21 boundary24=some boundary21 := by
  exact join_scan affine 1344 1408 block21 piece22 _ _ _ (by rfl) certPiece22 verified21
def piece20 := block20++piece21
theorem certPiece20 : scan affine 1280 piece20 boundary24=some boundary20 := by
  exact join_scan affine 1280 1344 block20 piece21 _ _ _ (by rfl) certPiece21 verified20
def piece19 := block19++piece20
theorem certPiece19 : scan affine 1216 piece19 boundary24=some boundary19 := by
  exact join_scan affine 1216 1280 block19 piece20 _ _ _ (by rfl) certPiece20 verified19
def piece18 := block18++piece19
theorem certPiece18 : scan affine 1152 piece18 boundary24=some boundary18 := by
  exact join_scan affine 1152 1216 block18 piece19 _ _ _ (by rfl) certPiece19 verified18
def piece17 := block17++piece18
theorem certPiece17 : scan affine 1088 piece17 boundary24=some boundary17 := by
  exact join_scan affine 1088 1152 block17 piece18 _ _ _ (by rfl) certPiece18 verified17
def piece16 := block16++piece17
theorem certPiece16 : scan affine 1024 piece16 boundary24=some boundary16 := by
  exact join_scan affine 1024 1088 block16 piece17 _ _ _ (by rfl) certPiece17 verified16
theorem lengthPiece16 : piece16.length=512 := by
  simp only [piece16,piece17,piece18,piece19,piece20,piece21,piece22,piece23,List.length_append]
  rfl
end KS.Stability.RitzSector1
