import KS.Stability.Ritz.GramFast
namespace KS.Stability.RitzGram
open ShotIntBox
set_option maxHeartbeats 0
set_option maxRecDepth 200000
private def val0 : ℕ→ℤ
  | 0=>0
  | _=>0
private theorem entry0_0 : fastPart .q .v 2 0 0 = val0 0 := by decide +kernel
private theorem row0 (k:Fin 1):fastPart .q .v 2 0 k.val=val0 k.val:=by
  fin_cases k
  · exact entry0_0
private def val1 : ℕ→ℤ
  | 0=>14904813874462205697441
  | 1=>14904813874462205697516
  | _=>0
private theorem entry1_0 : fastPart .q .v 2 1 0 = val1 0 := by decide +kernel
private theorem entry1_1 : fastPart .q .v 2 1 1 = val1 1 := by decide +kernel
private theorem row1 (k:Fin 2):fastPart .q .v 2 1 k.val=val1 k.val:=by
  fin_cases k
  · exact entry1_0
  · exact entry1_1
private def val2 : ℕ→ℤ
  | 0=>-42671732117227822422056
  | 1=>-15570486727268296406390
  | 2=>-42671732117227822421776
  | _=>0
private theorem entry2_0 : fastPart .q .v 2 2 0 = val2 0 := by decide +kernel
private theorem entry2_1 : fastPart .q .v 2 2 1 = val2 1 := by decide +kernel
private theorem entry2_2 : fastPart .q .v 2 2 2 = val2 2 := by decide +kernel
private theorem row2 (k:Fin 3):fastPart .q .v 2 2 k.val=val2 k.val:=by
  fin_cases k
  · exact entry2_0
  · exact entry2_1
  · exact entry2_2
private def val3 : ℕ→ℤ
  | 0=>-101418837311263537899796
  | 1=>9458766529733863476568
  | 2=>9458766533356765678984
  | 3=>-101418837311263537899351
  | _=>0
private theorem entry3_0 : fastPart .q .v 2 3 0 = val3 0 := by decide +kernel
private theorem entry3_1 : fastPart .q .v 2 3 1 = val3 1 := by decide +kernel
private theorem entry3_2 : fastPart .q .v 2 3 2 = val3 2 := by decide +kernel
private theorem entry3_3 : fastPart .q .v 2 3 3 = val3 3 := by decide +kernel
private theorem row3 (k:Fin 4):fastPart .q .v 2 3 k.val=val3 k.val:=by
  fin_cases k
  · exact entry3_0
  · exact entry3_1
  · exact entry3_2
  · exact entry3_3
private def val4 : ℕ→ℤ
  | 0=>902023947630149680745
  | 1=>498329755839644701801
  | 2=>153264735361761198239
  | 3=>498329767235540439127
  | 4=>902023947630149681258
  | _=>0
private theorem entry4_0 : fastPart .q .v 2 4 0 = val4 0 := by decide +kernel
private theorem entry4_1 : fastPart .q .v 2 4 1 = val4 1 := by decide +kernel
private theorem entry4_2 : fastPart .q .v 2 4 2 = val4 2 := by decide +kernel
private theorem entry4_3 : fastPart .q .v 2 4 3 = val4 3 := by decide +kernel
private theorem entry4_4 : fastPart .q .v 2 4 4 = val4 4 := by decide +kernel
private theorem row4 (k:Fin 5):fastPart .q .v 2 4 k.val=val4 k.val:=by
  fin_cases k
  · exact entry4_0
  · exact entry4_1
  · exact entry4_2
  · exact entry4_3
  · exact entry4_4
private def val5 : ℕ→ℤ
  | 0=>855266440168576046032
  | 1=>4464100724288122812459
  | 2=>956711813273481001352
  | 3=>956711820116842585853
  | 4=>4464100736107282213035
  | 5=>855266440168576046590
  | _=>0
private theorem entry5_0 : fastPart .q .v 2 5 0 = val5 0 := by decide +kernel
private theorem entry5_1 : fastPart .q .v 2 5 1 = val5 1 := by decide +kernel
private theorem entry5_2 : fastPart .q .v 2 5 2 = val5 2 := by decide +kernel
private theorem entry5_3 : fastPart .q .v 2 5 3 = val5 3 := by decide +kernel
private theorem entry5_4 : fastPart .q .v 2 5 4 = val5 4 := by decide +kernel
private theorem entry5_5 : fastPart .q .v 2 5 5 = val5 5 := by decide +kernel
private theorem row5 (k:Fin 6):fastPart .q .v 2 5 k.val=val5 k.val:=by
  fin_cases k
  · exact entry5_0
  · exact entry5_1
  · exact entry5_2
  · exact entry5_3
  · exact entry5_4
  · exact entry5_5
private def val6 : ℕ→ℤ
  | 0=>-48445766217567088993
  | 1=>-507519509298098475833
  | 2=>511356102487930084348
  | 3=>354487510399031269448
  | 4=>511356111116818680948
  | 5=>-507519503537728090606
  | 6=>-48445766217567088497
  | _=>0
private theorem entry6_0 : fastPart .q .v 2 6 0 = val6 0 := by decide +kernel
private theorem entry6_1 : fastPart .q .v 2 6 1 = val6 1 := by decide +kernel
private theorem entry6_2 : fastPart .q .v 2 6 2 = val6 2 := by decide +kernel
private theorem entry6_3 : fastPart .q .v 2 6 3 = val6 3 := by decide +kernel
private theorem entry6_4 : fastPart .q .v 2 6 4 = val6 4 := by decide +kernel
private theorem entry6_5 : fastPart .q .v 2 6 5 = val6 5 := by decide +kernel
private theorem entry6_6 : fastPart .q .v 2 6 6 = val6 6 := by decide +kernel
private theorem row6 (k:Fin 7):fastPart .q .v 2 6 k.val=val6 k.val:=by
  fin_cases k
  · exact entry6_0
  · exact entry6_1
  · exact entry6_2
  · exact entry6_3
  · exact entry6_4
  · exact entry6_5
  · exact entry6_6
private def val7 : ℕ→ℤ
  | 0=>1344785398926127349
  | 1=>26000536773912247727
  | 2=>-108348611605200850400
  | 3=>87207468445192713461
  | 4=>87207470138124706334
  | 5=>-108348607589952114099
  | 6=>26000537985495314524
  | 7=>1344785398926127809
  | _=>0
private theorem entry7_0 : fastPart .q .v 2 7 0 = val7 0 := by decide +kernel
private theorem entry7_1 : fastPart .q .v 2 7 1 = val7 1 := by decide +kernel
private theorem entry7_2 : fastPart .q .v 2 7 2 = val7 2 := by decide +kernel
private theorem entry7_3 : fastPart .q .v 2 7 3 = val7 3 := by decide +kernel
private theorem entry7_4 : fastPart .q .v 2 7 4 = val7 4 := by decide +kernel
private theorem entry7_5 : fastPart .q .v 2 7 5 = val7 5 := by decide +kernel
private theorem entry7_6 : fastPart .q .v 2 7 6 = val7 6 := by decide +kernel
private theorem entry7_7 : fastPart .q .v 2 7 7 = val7 7 := by decide +kernel
private theorem row7 (k:Fin 8):fastPart .q .v 2 7 k.val=val7 k.val:=by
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
  | 0=>-21345542743873846
  | 1=>-625470570829274709
  | 2=>10173095358037216128
  | 3=>-3571838514675672291
  | 4=>19616046337303368048
  | 5=>-3571837370431246440
  | 6=>10173096292813944417
  | 7=>-625470443440141236
  | 8=>-21345542743873426
  | _=>0
private theorem entry8_0 : fastPart .q .v 2 8 0 = val8 0 := by decide +kernel
private theorem entry8_1 : fastPart .q .v 2 8 1 = val8 1 := by decide +kernel
private theorem entry8_2 : fastPart .q .v 2 8 2 = val8 2 := by decide +kernel
private theorem entry8_3 : fastPart .q .v 2 8 3 = val8 3 := by decide +kernel
private theorem entry8_4 : fastPart .q .v 2 8 4 = val8 4 := by decide +kernel
private theorem entry8_5 : fastPart .q .v 2 8 5 = val8 5 := by decide +kernel
private theorem entry8_6 : fastPart .q .v 2 8 6 = val8 6 := by decide +kernel
private theorem entry8_7 : fastPart .q .v 2 8 7 = val8 7 := by decide +kernel
private theorem entry8_8 : fastPart .q .v 2 8 8 = val8 8 := by decide +kernel
private theorem row8 (k:Fin 9):fastPart .q .v 2 8 k.val=val8 k.val:=by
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
  | 0=>48654398202971
  | 1=>-1849514291686682
  | 2=>-687888092646342510
  | 3=>-2678598644596295737
  | 4=>2166337795481112130
  | 5=>2166337933488950975
  | 6=>-2678598320983056641
  | 7=>-687887982986622557
  | 8=>-1849506370358148
  | 9=>48654398203370
  | _=>0
private theorem entry9_0 : fastPart .q .v 2 9 0 = val9 0 := by decide +kernel
private theorem entry9_1 : fastPart .q .v 2 9 1 = val9 1 := by decide +kernel
private theorem entry9_2 : fastPart .q .v 2 9 2 = val9 2 := by decide +kernel
private theorem entry9_3 : fastPart .q .v 2 9 3 = val9 3 := by decide +kernel
private theorem entry9_4 : fastPart .q .v 2 9 4 = val9 4 := by decide +kernel
private theorem entry9_5 : fastPart .q .v 2 9 5 = val9 5 := by decide +kernel
private theorem entry9_6 : fastPart .q .v 2 9 6 = val9 6 := by decide +kernel
private theorem entry9_7 : fastPart .q .v 2 9 7 = val9 7 := by decide +kernel
private theorem entry9_8 : fastPart .q .v 2 9 8 = val9 8 := by decide +kernel
private theorem entry9_9 : fastPart .q .v 2 9 9 = val9 9 := by decide +kernel
private theorem row9 (k:Fin 10):fastPart .q .v 2 9 k.val=val9 k.val:=by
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
  | 0=>9287165799643
  | 1=>791265827224627
  | 2=>37235857162885056
  | 3=>329131139726482876
  | 4=>-709216222582440454
  | 5=>763047461478497392
  | 6=>-709216168551728935
  | 7=>329131190841073796
  | 8=>37235865538957341
  | 9=>791266199731289
  | 10=>9287165800002
  | _=>0
private theorem entry10_0 : fastPart .q .v 2 10 0 = val10 0 := by decide +kernel
private theorem entry10_1 : fastPart .q .v 2 10 1 = val10 1 := by decide +kernel
private theorem entry10_2 : fastPart .q .v 2 10 2 = val10 2 := by decide +kernel
private theorem entry10_3 : fastPart .q .v 2 10 3 = val10 3 := by decide +kernel
private theorem entry10_4 : fastPart .q .v 2 10 4 = val10 4 := by decide +kernel
private theorem entry10_5 : fastPart .q .v 2 10 5 = val10 5 := by decide +kernel
private theorem entry10_6 : fastPart .q .v 2 10 6 = val10 6 := by decide +kernel
private theorem entry10_7 : fastPart .q .v 2 10 7 = val10 7 := by decide +kernel
private theorem entry10_8 : fastPart .q .v 2 10 8 = val10 8 := by decide +kernel
private theorem entry10_9 : fastPart .q .v 2 10 9 = val10 9 := by decide +kernel
private theorem entry10_10 : fastPart .q .v 2 10 10 = val10 10 := by decide +kernel
private theorem row10 (k:Fin 11):fastPart .q .v 2 10 k.val=val10 k.val:=by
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
theorem low_qv2:lowPrice .q .v 2 = -239211457119528451692400:=by
  have E (n:ℕ) (hn:n<11) (k:Fin (n+1)):fastPart .q .v 2 n k.val=vals n k.val:=by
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
      exact (fastPart_eq .q .v ⟨2,by decide⟩ n (Finset.mem_range.mp hn) k).symm.trans (E n (Finset.mem_range.mp hn) k)
    _=_:=by decide +kernel

end KS.Stability.RitzGram
