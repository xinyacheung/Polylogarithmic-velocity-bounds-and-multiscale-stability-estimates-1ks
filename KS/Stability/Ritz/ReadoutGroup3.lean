import KS.Stability.Ritz.ReadoutChecked3
import KS.Stability.Ritz.Sector0Group3
import KS.Stability.Ritz.Sector1Group3
import KS.Stability.Ritz.GridReadoutJoin
namespace KS.Stability.RitzReadoutData
open RitzReadoutMode
theorem checkedPiece31 : Checked modes sqrt 1984 RitzSector0.piece31 RitzSector1.piece31 phase31 phase32 :=
  checked_of_scan modes sqrt 1984 RitzSector0.block31 RitzSector1.block31 phase31 phase32 block31
theorem checkedPiece30 : Checked modes sqrt 1920 RitzSector0.piece30 RitzSector1.piece30 phase30 phase32 :=
  join_at modes sqrt 1920 1984 RitzSector0.block30 RitzSector0.piece31 RitzSector1.block30 RitzSector1.piece31 phase30 phase31 phase32 (by rfl) (checked_of_scan modes sqrt 1920 RitzSector0.block30 RitzSector1.block30 phase30 phase31 block30) checkedPiece31
theorem checkedPiece29 : Checked modes sqrt 1856 RitzSector0.piece29 RitzSector1.piece29 phase29 phase32 :=
  join_at modes sqrt 1856 1920 RitzSector0.block29 RitzSector0.piece30 RitzSector1.block29 RitzSector1.piece30 phase29 phase30 phase32 (by rfl) (checked_of_scan modes sqrt 1856 RitzSector0.block29 RitzSector1.block29 phase29 phase30 block29) checkedPiece30
theorem checkedPiece28 : Checked modes sqrt 1792 RitzSector0.piece28 RitzSector1.piece28 phase28 phase32 :=
  join_at modes sqrt 1792 1856 RitzSector0.block28 RitzSector0.piece29 RitzSector1.block28 RitzSector1.piece29 phase28 phase29 phase32 (by rfl) (checked_of_scan modes sqrt 1792 RitzSector0.block28 RitzSector1.block28 phase28 phase29 block28) checkedPiece29
theorem checkedPiece27 : Checked modes sqrt 1728 RitzSector0.piece27 RitzSector1.piece27 phase27 phase32 :=
  join_at modes sqrt 1728 1792 RitzSector0.block27 RitzSector0.piece28 RitzSector1.block27 RitzSector1.piece28 phase27 phase28 phase32 (by rfl) (checked_of_scan modes sqrt 1728 RitzSector0.block27 RitzSector1.block27 phase27 phase28 block27) checkedPiece28
theorem checkedPiece26 : Checked modes sqrt 1664 RitzSector0.piece26 RitzSector1.piece26 phase26 phase32 :=
  join_at modes sqrt 1664 1728 RitzSector0.block26 RitzSector0.piece27 RitzSector1.block26 RitzSector1.piece27 phase26 phase27 phase32 (by rfl) (checked_of_scan modes sqrt 1664 RitzSector0.block26 RitzSector1.block26 phase26 phase27 block26) checkedPiece27
theorem checkedPiece25 : Checked modes sqrt 1600 RitzSector0.piece25 RitzSector1.piece25 phase25 phase32 :=
  join_at modes sqrt 1600 1664 RitzSector0.block25 RitzSector0.piece26 RitzSector1.block25 RitzSector1.piece26 phase25 phase26 phase32 (by rfl) (checked_of_scan modes sqrt 1600 RitzSector0.block25 RitzSector1.block25 phase25 phase26 block25) checkedPiece26
theorem checkedPiece24 : Checked modes sqrt 1536 RitzSector0.piece24 RitzSector1.piece24 phase24 phase32 :=
  join_at modes sqrt 1536 1600 RitzSector0.block24 RitzSector0.piece25 RitzSector1.block24 RitzSector1.piece25 phase24 phase25 phase32 (by rfl) (checked_of_scan modes sqrt 1536 RitzSector0.block24 RitzSector1.block24 phase24 phase25 block24) checkedPiece25
end KS.Stability.RitzReadoutData
