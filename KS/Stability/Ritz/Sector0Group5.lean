import KS.Stability.Ritz.Join
import KS.Stability.Ritz.Sector0Verified5
namespace KS.Stability.RitzSector0
open RitzState
def piece47 := block47
theorem certPiece47 : scan affine 3008 piece47 boundary48=some boundary47 := verified47
def piece46 := block46++piece47
theorem certPiece46 : scan affine 2944 piece46 boundary48=some boundary46 := by
  exact join_scan affine 2944 3008 block46 piece47 _ _ _ (by rfl) certPiece47 verified46
def piece45 := block45++piece46
theorem certPiece45 : scan affine 2880 piece45 boundary48=some boundary45 := by
  exact join_scan affine 2880 2944 block45 piece46 _ _ _ (by rfl) certPiece46 verified45
def piece44 := block44++piece45
theorem certPiece44 : scan affine 2816 piece44 boundary48=some boundary44 := by
  exact join_scan affine 2816 2880 block44 piece45 _ _ _ (by rfl) certPiece45 verified44
def piece43 := block43++piece44
theorem certPiece43 : scan affine 2752 piece43 boundary48=some boundary43 := by
  exact join_scan affine 2752 2816 block43 piece44 _ _ _ (by rfl) certPiece44 verified43
def piece42 := block42++piece43
theorem certPiece42 : scan affine 2688 piece42 boundary48=some boundary42 := by
  exact join_scan affine 2688 2752 block42 piece43 _ _ _ (by rfl) certPiece43 verified42
def piece41 := block41++piece42
theorem certPiece41 : scan affine 2624 piece41 boundary48=some boundary41 := by
  exact join_scan affine 2624 2688 block41 piece42 _ _ _ (by rfl) certPiece42 verified41
def piece40 := block40++piece41
theorem certPiece40 : scan affine 2560 piece40 boundary48=some boundary40 := by
  exact join_scan affine 2560 2624 block40 piece41 _ _ _ (by rfl) certPiece41 verified40
theorem lengthPiece40 : piece40.length=512 := by
  simp only [piece40,piece41,piece42,piece43,piece44,piece45,piece46,piece47,List.length_append]
  rfl
end KS.Stability.RitzSector0
