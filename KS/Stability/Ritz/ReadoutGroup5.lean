import KS.Stability.Ritz.ReadoutChecked5
import KS.Stability.Ritz.Sector0Group5
import KS.Stability.Ritz.Sector1Group5
import KS.Stability.Ritz.GridReadoutJoin
namespace KS.Stability.RitzReadoutData
open RitzReadoutMode
theorem checkedPiece47 : Checked modes sqrt 3008 RitzSector0.piece47 RitzSector1.piece47 phase47 phase48 :=
  checked_of_scan modes sqrt 3008 RitzSector0.block47 RitzSector1.block47 phase47 phase48 block47
theorem checkedPiece46 : Checked modes sqrt 2944 RitzSector0.piece46 RitzSector1.piece46 phase46 phase48 :=
  join_at modes sqrt 2944 3008 RitzSector0.block46 RitzSector0.piece47 RitzSector1.block46 RitzSector1.piece47 phase46 phase47 phase48 (by rfl) (checked_of_scan modes sqrt 2944 RitzSector0.block46 RitzSector1.block46 phase46 phase47 block46) checkedPiece47
theorem checkedPiece45 : Checked modes sqrt 2880 RitzSector0.piece45 RitzSector1.piece45 phase45 phase48 :=
  join_at modes sqrt 2880 2944 RitzSector0.block45 RitzSector0.piece46 RitzSector1.block45 RitzSector1.piece46 phase45 phase46 phase48 (by rfl) (checked_of_scan modes sqrt 2880 RitzSector0.block45 RitzSector1.block45 phase45 phase46 block45) checkedPiece46
theorem checkedPiece44 : Checked modes sqrt 2816 RitzSector0.piece44 RitzSector1.piece44 phase44 phase48 :=
  join_at modes sqrt 2816 2880 RitzSector0.block44 RitzSector0.piece45 RitzSector1.block44 RitzSector1.piece45 phase44 phase45 phase48 (by rfl) (checked_of_scan modes sqrt 2816 RitzSector0.block44 RitzSector1.block44 phase44 phase45 block44) checkedPiece45
theorem checkedPiece43 : Checked modes sqrt 2752 RitzSector0.piece43 RitzSector1.piece43 phase43 phase48 :=
  join_at modes sqrt 2752 2816 RitzSector0.block43 RitzSector0.piece44 RitzSector1.block43 RitzSector1.piece44 phase43 phase44 phase48 (by rfl) (checked_of_scan modes sqrt 2752 RitzSector0.block43 RitzSector1.block43 phase43 phase44 block43) checkedPiece44
theorem checkedPiece42 : Checked modes sqrt 2688 RitzSector0.piece42 RitzSector1.piece42 phase42 phase48 :=
  join_at modes sqrt 2688 2752 RitzSector0.block42 RitzSector0.piece43 RitzSector1.block42 RitzSector1.piece43 phase42 phase43 phase48 (by rfl) (checked_of_scan modes sqrt 2688 RitzSector0.block42 RitzSector1.block42 phase42 phase43 block42) checkedPiece43
theorem checkedPiece41 : Checked modes sqrt 2624 RitzSector0.piece41 RitzSector1.piece41 phase41 phase48 :=
  join_at modes sqrt 2624 2688 RitzSector0.block41 RitzSector0.piece42 RitzSector1.block41 RitzSector1.piece42 phase41 phase42 phase48 (by rfl) (checked_of_scan modes sqrt 2624 RitzSector0.block41 RitzSector1.block41 phase41 phase42 block41) checkedPiece42
theorem checkedPiece40 : Checked modes sqrt 2560 RitzSector0.piece40 RitzSector1.piece40 phase40 phase48 :=
  join_at modes sqrt 2560 2624 RitzSector0.block40 RitzSector0.piece41 RitzSector1.block40 RitzSector1.piece41 phase40 phase41 phase48 (by rfl) (checked_of_scan modes sqrt 2560 RitzSector0.block40 RitzSector1.block40 phase40 phase41 block40) checkedPiece41
end KS.Stability.RitzReadoutData
