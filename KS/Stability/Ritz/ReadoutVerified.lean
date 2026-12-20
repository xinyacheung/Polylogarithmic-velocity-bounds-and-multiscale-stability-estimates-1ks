import KS.Stability.Ritz.ReadoutGroup0
import KS.Stability.Ritz.ReadoutGroup1
import KS.Stability.Ritz.ReadoutGroup2
import KS.Stability.Ritz.ReadoutGroup3
import KS.Stability.Ritz.ReadoutGroup4
import KS.Stability.Ritz.ReadoutGroup5
import KS.Stability.Ritz.ReadoutGroup6
import KS.Stability.Ritz.ReadoutGroup7
import KS.Stability.Ritz.Sector0Certified
import KS.Stability.Ritz.Sector1Certified
namespace KS.Stability.RitzReadoutData
open RitzReadoutMode
theorem checkedSuffix7 : Checked modes sqrt 3584 RitzSector0.suffix7 RitzSector1.suffix7 phase56 phase64 :=
  checkedPiece56
theorem checkedSuffix6 : Checked modes sqrt 3072 RitzSector0.suffix6 RitzSector1.suffix6 phase48 phase64 :=
  join_at modes sqrt 3072 3584 RitzSector0.piece48 RitzSector0.suffix7 RitzSector1.piece48 RitzSector1.suffix7 phase48 phase56 phase64 (by rw [RitzSector0.lengthPiece48]) checkedPiece48 checkedSuffix7
theorem checkedSuffix5 : Checked modes sqrt 2560 RitzSector0.suffix5 RitzSector1.suffix5 phase40 phase64 :=
  join_at modes sqrt 2560 3072 RitzSector0.piece40 RitzSector0.suffix6 RitzSector1.piece40 RitzSector1.suffix6 phase40 phase48 phase64 (by rw [RitzSector0.lengthPiece40]) checkedPiece40 checkedSuffix6
theorem checkedSuffix4 : Checked modes sqrt 2048 RitzSector0.suffix4 RitzSector1.suffix4 phase32 phase64 :=
  join_at modes sqrt 2048 2560 RitzSector0.piece32 RitzSector0.suffix5 RitzSector1.piece32 RitzSector1.suffix5 phase32 phase40 phase64 (by rw [RitzSector0.lengthPiece32]) checkedPiece32 checkedSuffix5
theorem checkedSuffix3 : Checked modes sqrt 1536 RitzSector0.suffix3 RitzSector1.suffix3 phase24 phase64 :=
  join_at modes sqrt 1536 2048 RitzSector0.piece24 RitzSector0.suffix4 RitzSector1.piece24 RitzSector1.suffix4 phase24 phase32 phase64 (by rw [RitzSector0.lengthPiece24]) checkedPiece24 checkedSuffix4
theorem checkedSuffix2 : Checked modes sqrt 1024 RitzSector0.suffix2 RitzSector1.suffix2 phase16 phase64 :=
  join_at modes sqrt 1024 1536 RitzSector0.piece16 RitzSector0.suffix3 RitzSector1.piece16 RitzSector1.suffix3 phase16 phase24 phase64 (by rw [RitzSector0.lengthPiece16]) checkedPiece16 checkedSuffix3
theorem checkedSuffix1 : Checked modes sqrt 512 RitzSector0.suffix1 RitzSector1.suffix1 phase8 phase64 :=
  join_at modes sqrt 512 1024 RitzSector0.piece8 RitzSector0.suffix2 RitzSector1.piece8 RitzSector1.suffix2 phase8 phase16 phase64 (by rw [RitzSector0.lengthPiece8]) checkedPiece8 checkedSuffix2
theorem checkedSuffix0 : Checked modes sqrt 0 RitzSector0.suffix0 RitzSector1.suffix0 phase0 phase64 :=
  join_at modes sqrt 0 512 RitzSector0.piece0 RitzSector0.suffix1 RitzSector1.piece0 RitzSector1.suffix1 phase0 phase8 phase64 (by rw [RitzSector0.lengthPiece0]) checkedPiece0 checkedSuffix1

end KS.Stability.RitzReadoutData
