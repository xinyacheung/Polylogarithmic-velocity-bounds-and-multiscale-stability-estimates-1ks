import KS.Stability.Ritz.ReadoutChecked2
import KS.Stability.Ritz.Sector0Group2
import KS.Stability.Ritz.Sector1Group2
import KS.Stability.Ritz.GridReadoutJoin
namespace KS.Stability.RitzReadoutData
open RitzReadoutMode
theorem checkedPiece23 : Checked modes sqrt 1472 RitzSector0.piece23 RitzSector1.piece23 phase23 phase24 :=
  checked_of_scan modes sqrt 1472 RitzSector0.block23 RitzSector1.block23 phase23 phase24 block23
theorem checkedPiece22 : Checked modes sqrt 1408 RitzSector0.piece22 RitzSector1.piece22 phase22 phase24 :=
  join_at modes sqrt 1408 1472 RitzSector0.block22 RitzSector0.piece23 RitzSector1.block22 RitzSector1.piece23 phase22 phase23 phase24 (by rfl) (checked_of_scan modes sqrt 1408 RitzSector0.block22 RitzSector1.block22 phase22 phase23 block22) checkedPiece23
theorem checkedPiece21 : Checked modes sqrt 1344 RitzSector0.piece21 RitzSector1.piece21 phase21 phase24 :=
  join_at modes sqrt 1344 1408 RitzSector0.block21 RitzSector0.piece22 RitzSector1.block21 RitzSector1.piece22 phase21 phase22 phase24 (by rfl) (checked_of_scan modes sqrt 1344 RitzSector0.block21 RitzSector1.block21 phase21 phase22 block21) checkedPiece22
theorem checkedPiece20 : Checked modes sqrt 1280 RitzSector0.piece20 RitzSector1.piece20 phase20 phase24 :=
  join_at modes sqrt 1280 1344 RitzSector0.block20 RitzSector0.piece21 RitzSector1.block20 RitzSector1.piece21 phase20 phase21 phase24 (by rfl) (checked_of_scan modes sqrt 1280 RitzSector0.block20 RitzSector1.block20 phase20 phase21 block20) checkedPiece21
theorem checkedPiece19 : Checked modes sqrt 1216 RitzSector0.piece19 RitzSector1.piece19 phase19 phase24 :=
  join_at modes sqrt 1216 1280 RitzSector0.block19 RitzSector0.piece20 RitzSector1.block19 RitzSector1.piece20 phase19 phase20 phase24 (by rfl) (checked_of_scan modes sqrt 1216 RitzSector0.block19 RitzSector1.block19 phase19 phase20 block19) checkedPiece20
theorem checkedPiece18 : Checked modes sqrt 1152 RitzSector0.piece18 RitzSector1.piece18 phase18 phase24 :=
  join_at modes sqrt 1152 1216 RitzSector0.block18 RitzSector0.piece19 RitzSector1.block18 RitzSector1.piece19 phase18 phase19 phase24 (by rfl) (checked_of_scan modes sqrt 1152 RitzSector0.block18 RitzSector1.block18 phase18 phase19 block18) checkedPiece19
theorem checkedPiece17 : Checked modes sqrt 1088 RitzSector0.piece17 RitzSector1.piece17 phase17 phase24 :=
  join_at modes sqrt 1088 1152 RitzSector0.block17 RitzSector0.piece18 RitzSector1.block17 RitzSector1.piece18 phase17 phase18 phase24 (by rfl) (checked_of_scan modes sqrt 1088 RitzSector0.block17 RitzSector1.block17 phase17 phase18 block17) checkedPiece18
theorem checkedPiece16 : Checked modes sqrt 1024 RitzSector0.piece16 RitzSector1.piece16 phase16 phase24 :=
  join_at modes sqrt 1024 1088 RitzSector0.block16 RitzSector0.piece17 RitzSector1.block16 RitzSector1.piece17 phase16 phase17 phase24 (by rfl) (checked_of_scan modes sqrt 1024 RitzSector0.block16 RitzSector1.block16 phase16 phase17 block16) checkedPiece17
end KS.Stability.RitzReadoutData
