import KS.Stability.Ritz.ReadoutChecked1
import KS.Stability.Ritz.Sector0Group1
import KS.Stability.Ritz.Sector1Group1
import KS.Stability.Ritz.GridReadoutJoin
namespace KS.Stability.RitzReadoutData
open RitzReadoutMode
theorem checkedPiece15 : Checked modes sqrt 960 RitzSector0.piece15 RitzSector1.piece15 phase15 phase16 :=
  checked_of_scan modes sqrt 960 RitzSector0.block15 RitzSector1.block15 phase15 phase16 block15
theorem checkedPiece14 : Checked modes sqrt 896 RitzSector0.piece14 RitzSector1.piece14 phase14 phase16 :=
  join_at modes sqrt 896 960 RitzSector0.block14 RitzSector0.piece15 RitzSector1.block14 RitzSector1.piece15 phase14 phase15 phase16 (by rfl) (checked_of_scan modes sqrt 896 RitzSector0.block14 RitzSector1.block14 phase14 phase15 block14) checkedPiece15
theorem checkedPiece13 : Checked modes sqrt 832 RitzSector0.piece13 RitzSector1.piece13 phase13 phase16 :=
  join_at modes sqrt 832 896 RitzSector0.block13 RitzSector0.piece14 RitzSector1.block13 RitzSector1.piece14 phase13 phase14 phase16 (by rfl) (checked_of_scan modes sqrt 832 RitzSector0.block13 RitzSector1.block13 phase13 phase14 block13) checkedPiece14
theorem checkedPiece12 : Checked modes sqrt 768 RitzSector0.piece12 RitzSector1.piece12 phase12 phase16 :=
  join_at modes sqrt 768 832 RitzSector0.block12 RitzSector0.piece13 RitzSector1.block12 RitzSector1.piece13 phase12 phase13 phase16 (by rfl) (checked_of_scan modes sqrt 768 RitzSector0.block12 RitzSector1.block12 phase12 phase13 block12) checkedPiece13
theorem checkedPiece11 : Checked modes sqrt 704 RitzSector0.piece11 RitzSector1.piece11 phase11 phase16 :=
  join_at modes sqrt 704 768 RitzSector0.block11 RitzSector0.piece12 RitzSector1.block11 RitzSector1.piece12 phase11 phase12 phase16 (by rfl) (checked_of_scan modes sqrt 704 RitzSector0.block11 RitzSector1.block11 phase11 phase12 block11) checkedPiece12
theorem checkedPiece10 : Checked modes sqrt 640 RitzSector0.piece10 RitzSector1.piece10 phase10 phase16 :=
  join_at modes sqrt 640 704 RitzSector0.block10 RitzSector0.piece11 RitzSector1.block10 RitzSector1.piece11 phase10 phase11 phase16 (by rfl) (checked_of_scan modes sqrt 640 RitzSector0.block10 RitzSector1.block10 phase10 phase11 block10) checkedPiece11
theorem checkedPiece9 : Checked modes sqrt 576 RitzSector0.piece9 RitzSector1.piece9 phase9 phase16 :=
  join_at modes sqrt 576 640 RitzSector0.block9 RitzSector0.piece10 RitzSector1.block9 RitzSector1.piece10 phase9 phase10 phase16 (by rfl) (checked_of_scan modes sqrt 576 RitzSector0.block9 RitzSector1.block9 phase9 phase10 block9) checkedPiece10
theorem checkedPiece8 : Checked modes sqrt 512 RitzSector0.piece8 RitzSector1.piece8 phase8 phase16 :=
  join_at modes sqrt 512 576 RitzSector0.block8 RitzSector0.piece9 RitzSector1.block8 RitzSector1.piece9 phase8 phase9 phase16 (by rfl) (checked_of_scan modes sqrt 512 RitzSector0.block8 RitzSector1.block8 phase8 phase9 block8) checkedPiece9
end KS.Stability.RitzReadoutData
