import KS.Stability.Ritz.ReadoutChecked4
import KS.Stability.Ritz.Sector0Group4
import KS.Stability.Ritz.Sector1Group4
import KS.Stability.Ritz.GridReadoutJoin
namespace KS.Stability.RitzReadoutData
open RitzReadoutMode
theorem checkedPiece39 : Checked modes sqrt 2496 RitzSector0.piece39 RitzSector1.piece39 phase39 phase40 :=
  checked_of_scan modes sqrt 2496 RitzSector0.block39 RitzSector1.block39 phase39 phase40 block39
theorem checkedPiece38 : Checked modes sqrt 2432 RitzSector0.piece38 RitzSector1.piece38 phase38 phase40 :=
  join_at modes sqrt 2432 2496 RitzSector0.block38 RitzSector0.piece39 RitzSector1.block38 RitzSector1.piece39 phase38 phase39 phase40 (by rfl) (checked_of_scan modes sqrt 2432 RitzSector0.block38 RitzSector1.block38 phase38 phase39 block38) checkedPiece39
theorem checkedPiece37 : Checked modes sqrt 2368 RitzSector0.piece37 RitzSector1.piece37 phase37 phase40 :=
  join_at modes sqrt 2368 2432 RitzSector0.block37 RitzSector0.piece38 RitzSector1.block37 RitzSector1.piece38 phase37 phase38 phase40 (by rfl) (checked_of_scan modes sqrt 2368 RitzSector0.block37 RitzSector1.block37 phase37 phase38 block37) checkedPiece38
theorem checkedPiece36 : Checked modes sqrt 2304 RitzSector0.piece36 RitzSector1.piece36 phase36 phase40 :=
  join_at modes sqrt 2304 2368 RitzSector0.block36 RitzSector0.piece37 RitzSector1.block36 RitzSector1.piece37 phase36 phase37 phase40 (by rfl) (checked_of_scan modes sqrt 2304 RitzSector0.block36 RitzSector1.block36 phase36 phase37 block36) checkedPiece37
theorem checkedPiece35 : Checked modes sqrt 2240 RitzSector0.piece35 RitzSector1.piece35 phase35 phase40 :=
  join_at modes sqrt 2240 2304 RitzSector0.block35 RitzSector0.piece36 RitzSector1.block35 RitzSector1.piece36 phase35 phase36 phase40 (by rfl) (checked_of_scan modes sqrt 2240 RitzSector0.block35 RitzSector1.block35 phase35 phase36 block35) checkedPiece36
theorem checkedPiece34 : Checked modes sqrt 2176 RitzSector0.piece34 RitzSector1.piece34 phase34 phase40 :=
  join_at modes sqrt 2176 2240 RitzSector0.block34 RitzSector0.piece35 RitzSector1.block34 RitzSector1.piece35 phase34 phase35 phase40 (by rfl) (checked_of_scan modes sqrt 2176 RitzSector0.block34 RitzSector1.block34 phase34 phase35 block34) checkedPiece35
theorem checkedPiece33 : Checked modes sqrt 2112 RitzSector0.piece33 RitzSector1.piece33 phase33 phase40 :=
  join_at modes sqrt 2112 2176 RitzSector0.block33 RitzSector0.piece34 RitzSector1.block33 RitzSector1.piece34 phase33 phase34 phase40 (by rfl) (checked_of_scan modes sqrt 2112 RitzSector0.block33 RitzSector1.block33 phase33 phase34 block33) checkedPiece34
theorem checkedPiece32 : Checked modes sqrt 2048 RitzSector0.piece32 RitzSector1.piece32 phase32 phase40 :=
  join_at modes sqrt 2048 2112 RitzSector0.block32 RitzSector0.piece33 RitzSector1.block32 RitzSector1.piece33 phase32 phase33 phase40 (by rfl) (checked_of_scan modes sqrt 2048 RitzSector0.block32 RitzSector1.block32 phase32 phase33 block32) checkedPiece33
end KS.Stability.RitzReadoutData
