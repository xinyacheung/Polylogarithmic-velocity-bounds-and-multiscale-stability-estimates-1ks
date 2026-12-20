import KS.Stability.Ritz.Join
import KS.Stability.Ritz.Sector1Verified7
namespace KS.Stability.RitzSector1
open RitzState
def piece63 := block63
theorem certPiece63 : scan affine 4032 piece63 boundary64=some boundary63 := verified63
def piece62 := block62++piece63
theorem certPiece62 : scan affine 3968 piece62 boundary64=some boundary62 := by
  exact join_scan affine 3968 4032 block62 piece63 _ _ _ (by rfl) certPiece63 verified62
def piece61 := block61++piece62
theorem certPiece61 : scan affine 3904 piece61 boundary64=some boundary61 := by
  exact join_scan affine 3904 3968 block61 piece62 _ _ _ (by rfl) certPiece62 verified61
def piece60 := block60++piece61
theorem certPiece60 : scan affine 3840 piece60 boundary64=some boundary60 := by
  exact join_scan affine 3840 3904 block60 piece61 _ _ _ (by rfl) certPiece61 verified60
def piece59 := block59++piece60
theorem certPiece59 : scan affine 3776 piece59 boundary64=some boundary59 := by
  exact join_scan affine 3776 3840 block59 piece60 _ _ _ (by rfl) certPiece60 verified59
def piece58 := block58++piece59
theorem certPiece58 : scan affine 3712 piece58 boundary64=some boundary58 := by
  exact join_scan affine 3712 3776 block58 piece59 _ _ _ (by rfl) certPiece59 verified58
def piece57 := block57++piece58
theorem certPiece57 : scan affine 3648 piece57 boundary64=some boundary57 := by
  exact join_scan affine 3648 3712 block57 piece58 _ _ _ (by rfl) certPiece58 verified57
def piece56 := block56++piece57
theorem certPiece56 : scan affine 3584 piece56 boundary64=some boundary56 := by
  exact join_scan affine 3584 3648 block56 piece57 _ _ _ (by rfl) certPiece57 verified56
theorem lengthPiece56 : piece56.length=512 := by
  simp only [piece56,piece57,piece58,piece59,piece60,piece61,piece62,piece63,List.length_append]
  rfl
end KS.Stability.RitzSector1
