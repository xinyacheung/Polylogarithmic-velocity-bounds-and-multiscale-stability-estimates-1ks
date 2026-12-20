import KS.Stability.Ritz.Join
import KS.Stability.Ritz.Sector1Verified0
namespace KS.Stability.RitzSector1
open RitzState
def piece7 := block7
theorem certPiece7 : scan affine 448 piece7 boundary8=some boundary7 := verified7
def piece6 := block6++piece7
theorem certPiece6 : scan affine 384 piece6 boundary8=some boundary6 := by
  exact join_scan affine 384 448 block6 piece7 _ _ _ (by rfl) certPiece7 verified6
def piece5 := block5++piece6
theorem certPiece5 : scan affine 320 piece5 boundary8=some boundary5 := by
  exact join_scan affine 320 384 block5 piece6 _ _ _ (by rfl) certPiece6 verified5
def piece4 := block4++piece5
theorem certPiece4 : scan affine 256 piece4 boundary8=some boundary4 := by
  exact join_scan affine 256 320 block4 piece5 _ _ _ (by rfl) certPiece5 verified4
def piece3 := block3++piece4
theorem certPiece3 : scan affine 192 piece3 boundary8=some boundary3 := by
  exact join_scan affine 192 256 block3 piece4 _ _ _ (by rfl) certPiece4 verified3
def piece2 := block2++piece3
theorem certPiece2 : scan affine 128 piece2 boundary8=some boundary2 := by
  exact join_scan affine 128 192 block2 piece3 _ _ _ (by rfl) certPiece3 verified2
def piece1 := block1++piece2
theorem certPiece1 : scan affine 64 piece1 boundary8=some boundary1 := by
  exact join_scan affine 64 128 block1 piece2 _ _ _ (by rfl) certPiece2 verified1
def piece0 := block0++piece1
theorem certPiece0 : scan affine 0 piece0 boundary8=some boundary0 := by
  exact join_scan affine 0 64 block0 piece1 _ _ _ (by rfl) certPiece1 verified0
theorem lengthPiece0 : piece0.length=512 := by
  simp only [piece0,piece1,piece2,piece3,piece4,piece5,piece6,piece7,List.length_append]
  rfl
end KS.Stability.RitzSector1
