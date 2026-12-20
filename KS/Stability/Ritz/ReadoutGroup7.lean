import KS.Stability.Ritz.ReadoutChecked7
import KS.Stability.Ritz.Sector0Group7
import KS.Stability.Ritz.Sector1Group7
import KS.Stability.Ritz.GridReadoutJoin
namespace KS.Stability.RitzReadoutData
open RitzReadoutMode
theorem checkedPiece63 : Checked modes sqrt 4032 RitzSector0.piece63 RitzSector1.piece63 phase63 phase64 :=
  checked_of_scan modes sqrt 4032 RitzSector0.block63 RitzSector1.block63 phase63 phase64 block63
theorem checkedPiece62 : Checked modes sqrt 3968 RitzSector0.piece62 RitzSector1.piece62 phase62 phase64 :=
  join_at modes sqrt 3968 4032 RitzSector0.block62 RitzSector0.piece63 RitzSector1.block62 RitzSector1.piece63 phase62 phase63 phase64 (by rfl) (checked_of_scan modes sqrt 3968 RitzSector0.block62 RitzSector1.block62 phase62 phase63 block62) checkedPiece63
theorem checkedPiece61 : Checked modes sqrt 3904 RitzSector0.piece61 RitzSector1.piece61 phase61 phase64 :=
  join_at modes sqrt 3904 3968 RitzSector0.block61 RitzSector0.piece62 RitzSector1.block61 RitzSector1.piece62 phase61 phase62 phase64 (by rfl) (checked_of_scan modes sqrt 3904 RitzSector0.block61 RitzSector1.block61 phase61 phase62 block61) checkedPiece62
theorem checkedPiece60 : Checked modes sqrt 3840 RitzSector0.piece60 RitzSector1.piece60 phase60 phase64 :=
  join_at modes sqrt 3840 3904 RitzSector0.block60 RitzSector0.piece61 RitzSector1.block60 RitzSector1.piece61 phase60 phase61 phase64 (by rfl) (checked_of_scan modes sqrt 3840 RitzSector0.block60 RitzSector1.block60 phase60 phase61 block60) checkedPiece61
theorem checkedPiece59 : Checked modes sqrt 3776 RitzSector0.piece59 RitzSector1.piece59 phase59 phase64 :=
  join_at modes sqrt 3776 3840 RitzSector0.block59 RitzSector0.piece60 RitzSector1.block59 RitzSector1.piece60 phase59 phase60 phase64 (by rfl) (checked_of_scan modes sqrt 3776 RitzSector0.block59 RitzSector1.block59 phase59 phase60 block59) checkedPiece60
theorem checkedPiece58 : Checked modes sqrt 3712 RitzSector0.piece58 RitzSector1.piece58 phase58 phase64 :=
  join_at modes sqrt 3712 3776 RitzSector0.block58 RitzSector0.piece59 RitzSector1.block58 RitzSector1.piece59 phase58 phase59 phase64 (by rfl) (checked_of_scan modes sqrt 3712 RitzSector0.block58 RitzSector1.block58 phase58 phase59 block58) checkedPiece59
theorem checkedPiece57 : Checked modes sqrt 3648 RitzSector0.piece57 RitzSector1.piece57 phase57 phase64 :=
  join_at modes sqrt 3648 3712 RitzSector0.block57 RitzSector0.piece58 RitzSector1.block57 RitzSector1.piece58 phase57 phase58 phase64 (by rfl) (checked_of_scan modes sqrt 3648 RitzSector0.block57 RitzSector1.block57 phase57 phase58 block57) checkedPiece58
theorem checkedPiece56 : Checked modes sqrt 3584 RitzSector0.piece56 RitzSector1.piece56 phase56 phase64 :=
  join_at modes sqrt 3584 3648 RitzSector0.block56 RitzSector0.piece57 RitzSector1.block56 RitzSector1.piece57 phase56 phase57 phase64 (by rfl) (checked_of_scan modes sqrt 3584 RitzSector0.block56 RitzSector1.block56 phase56 phase57 block56) checkedPiece57
end KS.Stability.RitzReadoutData
