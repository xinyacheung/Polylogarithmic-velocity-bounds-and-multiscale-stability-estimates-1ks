import KS.Stability.Ritz.ReadoutChecked0
import KS.Stability.Ritz.Sector0Group0
import KS.Stability.Ritz.Sector1Group0
import KS.Stability.Ritz.GridReadoutJoin
namespace KS.Stability.RitzReadoutData
open RitzReadoutMode
theorem checkedPiece7 : Checked modes sqrt 448 RitzSector0.piece7 RitzSector1.piece7 phase7 phase8 :=
  checked_of_scan modes sqrt 448 RitzSector0.block7 RitzSector1.block7 phase7 phase8 block7
theorem checkedPiece6 : Checked modes sqrt 384 RitzSector0.piece6 RitzSector1.piece6 phase6 phase8 :=
  join_at modes sqrt 384 448 RitzSector0.block6 RitzSector0.piece7 RitzSector1.block6 RitzSector1.piece7 phase6 phase7 phase8 (by rfl) (checked_of_scan modes sqrt 384 RitzSector0.block6 RitzSector1.block6 phase6 phase7 block6) checkedPiece7
theorem checkedPiece5 : Checked modes sqrt 320 RitzSector0.piece5 RitzSector1.piece5 phase5 phase8 :=
  join_at modes sqrt 320 384 RitzSector0.block5 RitzSector0.piece6 RitzSector1.block5 RitzSector1.piece6 phase5 phase6 phase8 (by rfl) (checked_of_scan modes sqrt 320 RitzSector0.block5 RitzSector1.block5 phase5 phase6 block5) checkedPiece6
theorem checkedPiece4 : Checked modes sqrt 256 RitzSector0.piece4 RitzSector1.piece4 phase4 phase8 :=
  join_at modes sqrt 256 320 RitzSector0.block4 RitzSector0.piece5 RitzSector1.block4 RitzSector1.piece5 phase4 phase5 phase8 (by rfl) (checked_of_scan modes sqrt 256 RitzSector0.block4 RitzSector1.block4 phase4 phase5 block4) checkedPiece5
theorem checkedPiece3 : Checked modes sqrt 192 RitzSector0.piece3 RitzSector1.piece3 phase3 phase8 :=
  join_at modes sqrt 192 256 RitzSector0.block3 RitzSector0.piece4 RitzSector1.block3 RitzSector1.piece4 phase3 phase4 phase8 (by rfl) (checked_of_scan modes sqrt 192 RitzSector0.block3 RitzSector1.block3 phase3 phase4 block3) checkedPiece4
theorem checkedPiece2 : Checked modes sqrt 128 RitzSector0.piece2 RitzSector1.piece2 phase2 phase8 :=
  join_at modes sqrt 128 192 RitzSector0.block2 RitzSector0.piece3 RitzSector1.block2 RitzSector1.piece3 phase2 phase3 phase8 (by rfl) (checked_of_scan modes sqrt 128 RitzSector0.block2 RitzSector1.block2 phase2 phase3 block2) checkedPiece3
theorem checkedPiece1 : Checked modes sqrt 64 RitzSector0.piece1 RitzSector1.piece1 phase1 phase8 :=
  join_at modes sqrt 64 128 RitzSector0.block1 RitzSector0.piece2 RitzSector1.block1 RitzSector1.piece2 phase1 phase2 phase8 (by rfl) (checked_of_scan modes sqrt 64 RitzSector0.block1 RitzSector1.block1 phase1 phase2 block1) checkedPiece2
theorem checkedPiece0 : Checked modes sqrt 0 RitzSector0.piece0 RitzSector1.piece0 phase0 phase8 :=
  join_at modes sqrt 0 64 RitzSector0.block0 RitzSector0.piece1 RitzSector1.block0 RitzSector1.piece1 phase0 phase1 phase8 (by rfl) (checked_of_scan modes sqrt 0 RitzSector0.block0 RitzSector1.block0 phase0 phase1 block0) checkedPiece1
end KS.Stability.RitzReadoutData
