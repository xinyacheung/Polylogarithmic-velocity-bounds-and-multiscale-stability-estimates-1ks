import KS.Stability.Ritz.Join
import KS.Stability.Ritz.Sector1Verified1
namespace KS.Stability.RitzSector1
open RitzState
def piece15 := block15
theorem certPiece15 : scan affine 960 piece15 boundary16=some boundary15 := verified15
def piece14 := block14++piece15
theorem certPiece14 : scan affine 896 piece14 boundary16=some boundary14 := by
  exact join_scan affine 896 960 block14 piece15 _ _ _ (by rfl) certPiece15 verified14
def piece13 := block13++piece14
theorem certPiece13 : scan affine 832 piece13 boundary16=some boundary13 := by
  exact join_scan affine 832 896 block13 piece14 _ _ _ (by rfl) certPiece14 verified13
def piece12 := block12++piece13
theorem certPiece12 : scan affine 768 piece12 boundary16=some boundary12 := by
  exact join_scan affine 768 832 block12 piece13 _ _ _ (by rfl) certPiece13 verified12
def piece11 := block11++piece12
theorem certPiece11 : scan affine 704 piece11 boundary16=some boundary11 := by
  exact join_scan affine 704 768 block11 piece12 _ _ _ (by rfl) certPiece12 verified11
def piece10 := block10++piece11
theorem certPiece10 : scan affine 640 piece10 boundary16=some boundary10 := by
  exact join_scan affine 640 704 block10 piece11 _ _ _ (by rfl) certPiece11 verified10
def piece9 := block9++piece10
theorem certPiece9 : scan affine 576 piece9 boundary16=some boundary9 := by
  exact join_scan affine 576 640 block9 piece10 _ _ _ (by rfl) certPiece10 verified9
def piece8 := block8++piece9
theorem certPiece8 : scan affine 512 piece8 boundary16=some boundary8 := by
  exact join_scan affine 512 576 block8 piece9 _ _ _ (by rfl) certPiece9 verified8
theorem lengthPiece8 : piece8.length=512 := by
  simp only [piece8,piece9,piece10,piece11,piece12,piece13,piece14,piece15,List.length_append]
  rfl
end KS.Stability.RitzSector1
