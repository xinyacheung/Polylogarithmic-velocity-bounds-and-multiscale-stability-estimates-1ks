import KS.Stability.Ritz.ReadoutChecked6
import KS.Stability.Ritz.Sector0Group6
import KS.Stability.Ritz.Sector1Group6
import KS.Stability.Ritz.GridReadoutJoin
namespace KS.Stability.RitzReadoutData
open RitzReadoutMode
theorem checkedPiece55 : Checked modes sqrt 3520 RitzSector0.piece55 RitzSector1.piece55 phase55 phase56 :=
  checked_of_scan modes sqrt 3520 RitzSector0.block55 RitzSector1.block55 phase55 phase56 block55
theorem checkedPiece54 : Checked modes sqrt 3456 RitzSector0.piece54 RitzSector1.piece54 phase54 phase56 :=
  join_at modes sqrt 3456 3520 RitzSector0.block54 RitzSector0.piece55 RitzSector1.block54 RitzSector1.piece55 phase54 phase55 phase56 (by rfl) (checked_of_scan modes sqrt 3456 RitzSector0.block54 RitzSector1.block54 phase54 phase55 block54) checkedPiece55
theorem checkedPiece53 : Checked modes sqrt 3392 RitzSector0.piece53 RitzSector1.piece53 phase53 phase56 :=
  join_at modes sqrt 3392 3456 RitzSector0.block53 RitzSector0.piece54 RitzSector1.block53 RitzSector1.piece54 phase53 phase54 phase56 (by rfl) (checked_of_scan modes sqrt 3392 RitzSector0.block53 RitzSector1.block53 phase53 phase54 block53) checkedPiece54
theorem checkedPiece52 : Checked modes sqrt 3328 RitzSector0.piece52 RitzSector1.piece52 phase52 phase56 :=
  join_at modes sqrt 3328 3392 RitzSector0.block52 RitzSector0.piece53 RitzSector1.block52 RitzSector1.piece53 phase52 phase53 phase56 (by rfl) (checked_of_scan modes sqrt 3328 RitzSector0.block52 RitzSector1.block52 phase52 phase53 block52) checkedPiece53
theorem checkedPiece51 : Checked modes sqrt 3264 RitzSector0.piece51 RitzSector1.piece51 phase51 phase56 :=
  join_at modes sqrt 3264 3328 RitzSector0.block51 RitzSector0.piece52 RitzSector1.block51 RitzSector1.piece52 phase51 phase52 phase56 (by rfl) (checked_of_scan modes sqrt 3264 RitzSector0.block51 RitzSector1.block51 phase51 phase52 block51) checkedPiece52
theorem checkedPiece50 : Checked modes sqrt 3200 RitzSector0.piece50 RitzSector1.piece50 phase50 phase56 :=
  join_at modes sqrt 3200 3264 RitzSector0.block50 RitzSector0.piece51 RitzSector1.block50 RitzSector1.piece51 phase50 phase51 phase56 (by rfl) (checked_of_scan modes sqrt 3200 RitzSector0.block50 RitzSector1.block50 phase50 phase51 block50) checkedPiece51
theorem checkedPiece49 : Checked modes sqrt 3136 RitzSector0.piece49 RitzSector1.piece49 phase49 phase56 :=
  join_at modes sqrt 3136 3200 RitzSector0.block49 RitzSector0.piece50 RitzSector1.block49 RitzSector1.piece50 phase49 phase50 phase56 (by rfl) (checked_of_scan modes sqrt 3136 RitzSector0.block49 RitzSector1.block49 phase49 phase50 block49) checkedPiece50
theorem checkedPiece48 : Checked modes sqrt 3072 RitzSector0.piece48 RitzSector1.piece48 phase48 phase56 :=
  join_at modes sqrt 3072 3136 RitzSector0.block48 RitzSector0.piece49 RitzSector1.block48 RitzSector1.piece49 phase48 phase49 phase56 (by rfl) (checked_of_scan modes sqrt 3072 RitzSector0.block48 RitzSector1.block48 phase48 phase49 block48) checkedPiece49
end KS.Stability.RitzReadoutData
