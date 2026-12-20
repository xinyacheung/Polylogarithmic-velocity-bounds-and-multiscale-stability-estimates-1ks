import KS.Stability.Ritz.Join
import KS.Stability.Ritz.Sector1Verified6
namespace KS.Stability.RitzSector1
open RitzState
def piece55 := block55
theorem certPiece55 : scan affine 3520 piece55 boundary56=some boundary55 := verified55
def piece54 := block54++piece55
theorem certPiece54 : scan affine 3456 piece54 boundary56=some boundary54 := by
  exact join_scan affine 3456 3520 block54 piece55 _ _ _ (by rfl) certPiece55 verified54
def piece53 := block53++piece54
theorem certPiece53 : scan affine 3392 piece53 boundary56=some boundary53 := by
  exact join_scan affine 3392 3456 block53 piece54 _ _ _ (by rfl) certPiece54 verified53
def piece52 := block52++piece53
theorem certPiece52 : scan affine 3328 piece52 boundary56=some boundary52 := by
  exact join_scan affine 3328 3392 block52 piece53 _ _ _ (by rfl) certPiece53 verified52
def piece51 := block51++piece52
theorem certPiece51 : scan affine 3264 piece51 boundary56=some boundary51 := by
  exact join_scan affine 3264 3328 block51 piece52 _ _ _ (by rfl) certPiece52 verified51
def piece50 := block50++piece51
theorem certPiece50 : scan affine 3200 piece50 boundary56=some boundary50 := by
  exact join_scan affine 3200 3264 block50 piece51 _ _ _ (by rfl) certPiece51 verified50
def piece49 := block49++piece50
theorem certPiece49 : scan affine 3136 piece49 boundary56=some boundary49 := by
  exact join_scan affine 3136 3200 block49 piece50 _ _ _ (by rfl) certPiece50 verified49
def piece48 := block48++piece49
theorem certPiece48 : scan affine 3072 piece48 boundary56=some boundary48 := by
  exact join_scan affine 3072 3136 block48 piece49 _ _ _ (by rfl) certPiece49 verified48
theorem lengthPiece48 : piece48.length=512 := by
  simp only [piece48,piece49,piece50,piece51,piece52,piece53,piece54,piece55,List.length_append]
  rfl
end KS.Stability.RitzSector1
