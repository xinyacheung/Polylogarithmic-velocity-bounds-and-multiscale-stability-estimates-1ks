import KS.Stability.Ritz.GramFast
namespace KS.Stability.RitzGram
open ShotIntBox
set_option maxHeartbeats 0
set_option maxRecDepth 200000
private def val0 : ℕ→ℤ
  | 0=>0
  | _=>0
private theorem entry0_0 : fastPart .q .v 1 0 0 = val0 0 := by decide +kernel
private theorem row0 (k:Fin 1):fastPart .q .v 1 0 k.val=val0 k.val:=by
  fin_cases k
  · exact entry0_0
private def val1 : ℕ→ℤ
  | 0=>36491051557129490063769
  | 1=>36491051557129490063865
  | _=>0
private theorem entry1_0 : fastPart .q .v 1 1 0 = val1 0 := by decide +kernel
private theorem entry1_1 : fastPart .q .v 1 1 1 = val1 1 := by decide +kernel
private theorem row1 (k:Fin 2):fastPart .q .v 1 1 k.val=val1 k.val:=by
  fin_cases k
  · exact entry1_0
  · exact entry1_1
private def val2 : ℕ→ℤ
  | 0=>45579589609394102530511
  | 1=>21560119170590690075394
  | 2=>45579589609394102530916
  | _=>0
private theorem entry2_0 : fastPart .q .v 1 2 0 = val2 0 := by decide +kernel
private theorem entry2_1 : fastPart .q .v 1 2 1 = val2 1 := by decide +kernel
private theorem entry2_2 : fastPart .q .v 1 2 2 = val2 2 := by decide +kernel
private theorem row2 (k:Fin 3):fastPart .q .v 1 2 k.val=val2 k.val:=by
  fin_cases k
  · exact entry2_0
  · exact entry2_1
  · exact entry2_2
private def val3 : ℕ→ℤ
  | 0=>-109257072882365270090049
  | 1=>-21755569232193710019522
  | 2=>-21755569226317859452709
  | 3=>-109257072882365270089265
  | _=>0
private theorem entry3_0 : fastPart .q .v 1 3 0 = val3 0 := by decide +kernel
private theorem entry3_1 : fastPart .q .v 1 3 1 = val3 1 := by decide +kernel
private theorem entry3_2 : fastPart .q .v 1 3 2 = val3 2 := by decide +kernel
private theorem entry3_3 : fastPart .q .v 1 3 3 = val3 3 := by decide +kernel
private theorem row3 (k:Fin 4):fastPart .q .v 1 3 k.val=val3 k.val:=by
  fin_cases k
  · exact entry3_0
  · exact entry3_1
  · exact entry3_2
  · exact entry3_3
private def val4 : ℕ→ℤ
  | 0=>9723025980387784525767
  | 1=>-1818395588306371239784
  | 2=>-3995030238241292926763
  | 3=>-1818395567358686878142
  | 4=>9723025980387784526936
  | _=>0
private theorem entry4_0 : fastPart .q .v 1 4 0 = val4 0 := by decide +kernel
private theorem entry4_1 : fastPart .q .v 1 4 1 = val4 1 := by decide +kernel
private theorem entry4_2 : fastPart .q .v 1 4 2 = val4 2 := by decide +kernel
private theorem entry4_3 : fastPart .q .v 1 4 3 = val4 3 := by decide +kernel
private theorem entry4_4 : fastPart .q .v 1 4 4 = val4 4 := by decide +kernel
private theorem row4 (k:Fin 5):fastPart .q .v 1 4 k.val=val4 k.val:=by
  fin_cases k
  · exact entry4_0
  · exact entry4_1
  · exact entry4_2
  · exact entry4_3
  · exact entry4_4
private def val5 : ℕ→ℤ
  | 0=>457690938888574265166
  | 1=>7469129247916752331948
  | 2=>3944518235788306830099
  | 3=>3944518250361299123916
  | 4=>7469129273200397900837
  | 5=>457690938888574266643
  | _=>0
private theorem entry5_0 : fastPart .q .v 1 5 0 = val5 0 := by decide +kernel
private theorem entry5_1 : fastPart .q .v 1 5 1 = val5 1 := by decide +kernel
private theorem entry5_2 : fastPart .q .v 1 5 2 = val5 2 := by decide +kernel
private theorem entry5_3 : fastPart .q .v 1 5 3 = val5 3 := by decide +kernel
private theorem entry5_4 : fastPart .q .v 1 5 4 = val5 4 := by decide +kernel
private theorem entry5_5 : fastPart .q .v 1 5 5 = val5 5 := by decide +kernel
private theorem row5 (k:Fin 6):fastPart .q .v 1 5 k.val=val5 k.val:=by
  fin_cases k
  · exact entry5_0
  · exact entry5_1
  · exact entry5_2
  · exact entry5_3
  · exact entry5_4
  · exact entry5_5
private def val6 : ℕ→ℤ
  | 0=>-73968043273214582968
  | 1=>-1117726983491261539789
  | 2=>1161593766832078917556
  | 3=>1399067034253335856141
  | 4=>1161593786497122217891
  | 5=>-1117726968599864531865
  | 6=>-73968043273214581368
  | _=>0
private theorem entry6_0 : fastPart .q .v 1 6 0 = val6 0 := by decide +kernel
private theorem entry6_1 : fastPart .q .v 1 6 1 = val6 1 := by decide +kernel
private theorem entry6_2 : fastPart .q .v 1 6 2 = val6 2 := by decide +kernel
private theorem entry6_3 : fastPart .q .v 1 6 3 = val6 3 := by decide +kernel
private theorem entry6_4 : fastPart .q .v 1 6 4 = val6 4 := by decide +kernel
private theorem entry6_5 : fastPart .q .v 1 6 5 = val6 5 := by decide +kernel
private theorem entry6_6 : fastPart .q .v 1 6 6 = val6 6 := by decide +kernel
private theorem row6 (k:Fin 7):fastPart .q .v 1 6 k.val=val6 k.val:=by
  fin_cases k
  · exact entry6_0
  · exact entry6_1
  · exact entry6_2
  · exact entry6_3
  · exact entry6_4
  · exact entry6_5
  · exact entry6_6
private def val7 : ℕ→ℤ
  | 0=>4079436069254832409
  | 1=>89490701617886548457
  | 2=>-202698855440092409421
  | 3=>250879744309257153841
  | 4=>250879749017425530436
  | 5=>-202698845309178495101
  | 6=>89490705474080694686
  | 7=>4079436069254834018
  | _=>0
private theorem entry7_0 : fastPart .q .v 1 7 0 = val7 0 := by decide +kernel
private theorem entry7_1 : fastPart .q .v 1 7 1 = val7 1 := by decide +kernel
private theorem entry7_2 : fastPart .q .v 1 7 2 = val7 2 := by decide +kernel
private theorem entry7_3 : fastPart .q .v 1 7 3 = val7 3 := by decide +kernel
private theorem entry7_4 : fastPart .q .v 1 7 4 = val7 4 := by decide +kernel
private theorem entry7_5 : fastPart .q .v 1 7 5 = val7 5 := by decide +kernel
private theorem entry7_6 : fastPart .q .v 1 7 6 = val7 6 := by decide +kernel
private theorem entry7_7 : fastPart .q .v 1 7 7 = val7 7 := by decide +kernel
private theorem row7 (k:Fin 8):fastPart .q .v 1 7 k.val=val7 k.val:=by
  fin_cases k
  · exact entry7_0
  · exact entry7_1
  · exact entry7_2
  · exact entry7_3
  · exact entry7_4
  · exact entry7_5
  · exact entry7_6
  · exact entry7_7
private def val8 : ℕ→ℤ
  | 0=>-144679460851280197
  | 1=>-4613163328116145204
  | 2=>11593115560821796552
  | 3=>-5874363087290011507
  | 4=>62752739134992331452
  | 5=>-5874359764958062551
  | 6=>11593118269396727404
  | 7=>-4613162871609041800
  | 8=>-144679460851278510
  | _=>0
private theorem entry8_0 : fastPart .q .v 1 8 0 = val8 0 := by decide +kernel
private theorem entry8_1 : fastPart .q .v 1 8 1 = val8 1 := by decide +kernel
private theorem entry8_2 : fastPart .q .v 1 8 2 = val8 2 := by decide +kernel
private theorem entry8_3 : fastPart .q .v 1 8 3 = val8 3 := by decide +kernel
private theorem entry8_4 : fastPart .q .v 1 8 4 = val8 4 := by decide +kernel
private theorem entry8_5 : fastPart .q .v 1 8 5 = val8 5 := by decide +kernel
private theorem entry8_6 : fastPart .q .v 1 8 6 = val8 6 := by decide +kernel
private theorem entry8_7 : fastPart .q .v 1 8 7 = val8 7 := by decide +kernel
private theorem entry8_8 : fastPart .q .v 1 8 8 = val8 8 := by decide +kernel
private theorem row8 (k:Fin 9):fastPart .q .v 1 8 k.val=val8 k.val:=by
  fin_cases k
  · exact entry8_0
  · exact entry8_1
  · exact entry8_2
  · exact entry8_3
  · exact entry8_4
  · exact entry8_5
  · exact entry8_6
  · exact entry8_7
  · exact entry8_8
private def val9 : ℕ→ℤ
  | 0=>3718298874583467
  | 1=>165942846150638632
  | 2=>-424924623658259289
  | 3=>-8999524089317000441
  | 4=>6964278100594353161
  | 5=>6964278556188676700
  | 6=>-8999523086079320637
  | 7=>-424924249106677422
  | 8=>165942878855381295
  | 9=>3718298874585191
  | _=>0
private theorem entry9_0 : fastPart .q .v 1 9 0 = val9 0 := by decide +kernel
private theorem entry9_1 : fastPart .q .v 1 9 1 = val9 1 := by decide +kernel
private theorem entry9_2 : fastPart .q .v 1 9 2 = val9 2 := by decide +kernel
private theorem entry9_3 : fastPart .q .v 1 9 3 = val9 3 := by decide +kernel
private theorem entry9_4 : fastPart .q .v 1 9 4 = val9 4 := by decide +kernel
private theorem entry9_5 : fastPart .q .v 1 9 5 = val9 5 := by decide +kernel
private theorem entry9_6 : fastPart .q .v 1 9 6 = val9 6 := by decide +kernel
private theorem entry9_7 : fastPart .q .v 1 9 7 = val9 7 := by decide +kernel
private theorem entry9_8 : fastPart .q .v 1 9 8 = val9 8 := by decide +kernel
private theorem entry9_9 : fastPart .q .v 1 9 9 = val9 9 := by decide +kernel
private theorem row9 (k:Fin 10):fastPart .q .v 1 9 k.val=val9 k.val:=by
  fin_cases k
  · exact entry9_0
  · exact entry9_1
  · exact entry9_2
  · exact entry9_3
  · exact entry9_4
  · exact entry9_5
  · exact entry9_6
  · exact entry9_7
  · exact entry9_8
  · exact entry9_9
private def val10 : ℕ→ℤ
  | 0=>-69059952596949
  | 1=>-4215260809836337
  | 2=>20305830408822370
  | 3=>1051541605996570556
  | 4=>-2058085299459205095
  | 5=>2468933276816863290
  | 6=>-2058085104676281996
  | 7=>1051541777833145679
  | 8=>20305864168746255
  | 9=>-4215259168548180
  | 10=>-69059952595197
  | _=>0
private theorem entry10_0 : fastPart .q .v 1 10 0 = val10 0 := by decide +kernel
private theorem entry10_1 : fastPart .q .v 1 10 1 = val10 1 := by decide +kernel
private theorem entry10_2 : fastPart .q .v 1 10 2 = val10 2 := by decide +kernel
private theorem entry10_3 : fastPart .q .v 1 10 3 = val10 3 := by decide +kernel
private theorem entry10_4 : fastPart .q .v 1 10 4 = val10 4 := by decide +kernel
private theorem entry10_5 : fastPart .q .v 1 10 5 = val10 5 := by decide +kernel
private theorem entry10_6 : fastPart .q .v 1 10 6 = val10 6 := by decide +kernel
private theorem entry10_7 : fastPart .q .v 1 10 7 = val10 7 := by decide +kernel
private theorem entry10_8 : fastPart .q .v 1 10 8 = val10 8 := by decide +kernel
private theorem entry10_9 : fastPart .q .v 1 10 9 = val10 9 := by decide +kernel
private theorem entry10_10 : fastPart .q .v 1 10 10 = val10 10 := by decide +kernel
private theorem row10 (k:Fin 11):fastPart .q .v 1 10 k.val=val10 k.val:=by
  fin_cases k
  · exact entry10_0
  · exact entry10_1
  · exact entry10_2
  · exact entry10_3
  · exact entry10_4
  · exact entry10_5
  · exact entry10_6
  · exact entry10_7
  · exact entry10_8
  · exact entry10_9
  · exact entry10_10
private def vals : ℕ→ℕ→ℤ
  | 0=>val0
  | 1=>val1
  | 2=>val2
  | 3=>val3
  | 4=>val4
  | 5=>val5
  | 6=>val6
  | 7=>val7
  | 8=>val8
  | 9=>val9
  | 10=>val10
  | _=>fun _=>0
theorem low_qv1:lowPrice .q .v 1 = -39084027209704124134852:=by
  have E (n:ℕ) (hn:n<11) (k:Fin (n+1)):fastPart .q .v 1 n k.val=vals n k.val:=by
    interval_cases n
    · exact row0 k
    · exact row1 k
    · exact row2 k
    · exact row3 k
    · exact row4 k
    · exact row5 k
    · exact row6 k
    · exact row7 k
    · exact row8 k
    · exact row9 k
    · exact row10 k
  calc
    _=sumZ 11 vals:=by
      rw [lowPrice,sumZ_eq,sumZ_eq];apply Finset.sum_congr rfl;intro n hn;apply Finset.sum_congr rfl;intro k _
      exact (fastPart_eq .q .v ⟨1,by decide⟩ n (Finset.mem_range.mp hn) k).symm.trans (E n (Finset.mem_range.mp hn) k)
    _=_:=by decide +kernel

end KS.Stability.RitzGram
