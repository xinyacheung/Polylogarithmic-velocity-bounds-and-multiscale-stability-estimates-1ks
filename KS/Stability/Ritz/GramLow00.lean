import KS.Stability.Ritz.GramFast
namespace KS.Stability.RitzGram
open ShotIntBox
set_option maxHeartbeats 0
set_option maxRecDepth 200000
private def val0 : ℕ→ℤ
  | 0=>0
  | _=>0
private theorem entry0_0 : fastPart .y .y 0 0 0 = val0 0 := by decide +kernel
private theorem row0 (k:Fin 1):fastPart .y .y 0 0 k.val=val0 k.val:=by
  fin_cases k
  · exact entry0_0
private def val1 : ℕ→ℤ
  | 0=>3360927994525967630620
  | 1=>3360927994525967630692
  | _=>0
private theorem entry1_0 : fastPart .y .y 0 1 0 = val1 0 := by decide +kernel
private theorem entry1_1 : fastPart .y .y 0 1 1 = val1 1 := by decide +kernel
private theorem row1 (k:Fin 2):fastPart .y .y 0 1 k.val=val1 k.val:=by
  fin_cases k
  · exact entry1_0
  · exact entry1_1
private def val2 : ℕ→ℤ
  | 0=>3590941971543237997158
  | 1=>11250182757323472354363
  | 2=>3590941971543237997365
  | _=>0
private theorem entry2_0 : fastPart .y .y 0 2 0 = val2 0 := by decide +kernel
private theorem entry2_1 : fastPart .y .y 0 2 1 = val2 1 := by decide +kernel
private theorem entry2_2 : fastPart .y .y 0 2 2 = val2 2 := by decide +kernel
private theorem row2 (k:Fin 3):fastPart .y .y 0 2 k.val=val2 k.val:=by
  fin_cases k
  · exact entry2_0
  · exact entry2_1
  · exact entry2_2
private def val3 : ℕ→ℤ
  | 0=>18455155275456752023701
  | 1=>4136713910458993954667
  | 2=>4136713914602087664455
  | 3=>18455155275456752024159
  | _=>0
private theorem entry3_0 : fastPart .y .y 0 3 0 = val3 0 := by decide +kernel
private theorem entry3_1 : fastPart .y .y 0 3 1 = val3 1 := by decide +kernel
private theorem entry3_2 : fastPart .y .y 0 3 2 = val3 2 := by decide +kernel
private theorem entry3_3 : fastPart .y .y 0 3 3 = val3 3 := by decide +kernel
private theorem row3 (k:Fin 4):fastPart .y .y 0 3 k.val=val3 k.val:=by
  fin_cases k
  · exact entry3_0
  · exact entry3_1
  · exact entry3_2
  · exact entry3_3
private def val4 : ℕ→ℤ
  | 0=>-7904995926432405978333
  | 1=>-308928469022358331749
  | 2=>2603788285514011344376
  | 3=>-308928455089078559104
  | 4=>-7904995926432405977514
  | _=>0
private theorem entry4_0 : fastPart .y .y 0 4 0 = val4 0 := by decide +kernel
private theorem entry4_1 : fastPart .y .y 0 4 1 = val4 1 := by decide +kernel
private theorem entry4_2 : fastPart .y .y 0 4 2 = val4 2 := by decide +kernel
private theorem entry4_3 : fastPart .y .y 0 4 3 = val4 3 := by decide +kernel
private theorem entry4_4 : fastPart .y .y 0 4 4 = val4 4 := by decide +kernel
private theorem row4 (k:Fin 5):fastPart .y .y 0 4 k.val=val4 k.val:=by
  fin_cases k
  · exact entry4_0
  · exact entry4_1
  · exact entry4_2
  · exact entry4_3
  · exact entry4_4
private def val5 : ℕ→ℤ
  | 0=>913013344111762501231
  | 1=>-1865487075999116099665
  | 2=>-1125392130566718585484
  | 3=>-1125392119874368519331
  | 4=>-1865487057746684620122
  | 5=>913013344111762502502
  | _=>0
private theorem entry5_0 : fastPart .y .y 0 5 0 = val5 0 := by decide +kernel
private theorem entry5_1 : fastPart .y .y 0 5 1 = val5 1 := by decide +kernel
private theorem entry5_2 : fastPart .y .y 0 5 2 = val5 2 := by decide +kernel
private theorem entry5_3 : fastPart .y .y 0 5 3 = val5 3 := by decide +kernel
private theorem entry5_4 : fastPart .y .y 0 5 4 = val5 4 := by decide +kernel
private theorem entry5_5 : fastPart .y .y 0 5 5 = val5 5 := by decide +kernel
private theorem row5 (k:Fin 6):fastPart .y .y 0 5 k.val=val5 k.val:=by
  fin_cases k
  · exact entry5_0
  · exact entry5_1
  · exact entry5_2
  · exact entry5_3
  · exact entry5_4
  · exact entry5_5
private def val6 : ℕ→ℤ
  | 0=>-45303882992362881089
  | 1=>387167827046310105141
  | 2=>-457628382523686489255
  | 3=>-641963974337336780693
  | 4=>-457628365865291218671
  | 5=>387167839495206295327
  | 6=>-45303882992362879433
  | _=>0
private theorem entry6_0 : fastPart .y .y 0 6 0 = val6 0 := by decide +kernel
private theorem entry6_1 : fastPart .y .y 0 6 1 = val6 1 := by decide +kernel
private theorem entry6_2 : fastPart .y .y 0 6 2 = val6 2 := by decide +kernel
private theorem entry6_3 : fastPart .y .y 0 6 3 = val6 3 := by decide +kernel
private theorem entry6_4 : fastPart .y .y 0 6 4 = val6 4 := by decide +kernel
private theorem entry6_5 : fastPart .y .y 0 6 5 = val6 5 := by decide +kernel
private theorem entry6_6 : fastPart .y .y 0 6 6 = val6 6 := by decide +kernel
private theorem row6 (k:Fin 7):fastPart .y .y 0 6 k.val=val6 k.val:=by
  fin_cases k
  · exact entry6_0
  · exact entry6_1
  · exact entry6_2
  · exact entry6_3
  · exact entry6_4
  · exact entry6_5
  · exact entry6_6
private def val7 : ℕ→ℤ
  | 0=>707170028253893848
  | 1=>-45207907326382877021
  | 2=>-4336661776381909677
  | 3=>-147464524310784155549
  | 4=>-147464520407595367323
  | 5=>-4336652200075889186
  | 6=>-45207903544578219151
  | 7=>707170028253895849
  | _=>0
private theorem entry7_0 : fastPart .y .y 0 7 0 = val7 0 := by decide +kernel
private theorem entry7_1 : fastPart .y .y 0 7 1 = val7 1 := by decide +kernel
private theorem entry7_2 : fastPart .y .y 0 7 2 = val7 2 := by decide +kernel
private theorem entry7_3 : fastPart .y .y 0 7 3 = val7 3 := by decide +kernel
private theorem entry7_4 : fastPart .y .y 0 7 4 = val7 4 := by decide +kernel
private theorem entry7_5 : fastPart .y .y 0 7 5 = val7 5 := by decide +kernel
private theorem entry7_6 : fastPart .y .y 0 7 6 = val7 6 := by decide +kernel
private theorem entry7_7 : fastPart .y .y 0 7 7 = val7 7 := by decide +kernel
private theorem row7 (k:Fin 8):fastPart .y .y 0 7 k.val=val7 k.val:=by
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
  | 0=>46094715536140004
  | 1=>3759206733065757287
  | 2=>14115621981447894971
  | 3=>-12021191584638509358
  | 4=>-38113015725784257283
  | 5=>-12021188363020037614
  | 6=>14115624738242093358
  | 7=>3759207259203642272
  | 8=>46094715536142412
  | _=>0
private theorem entry8_0 : fastPart .y .y 0 8 0 = val8 0 := by decide +kernel
private theorem entry8_1 : fastPart .y .y 0 8 1 = val8 1 := by decide +kernel
private theorem entry8_2 : fastPart .y .y 0 8 2 = val8 2 := by decide +kernel
private theorem entry8_3 : fastPart .y .y 0 8 3 = val8 3 := by decide +kernel
private theorem entry8_4 : fastPart .y .y 0 8 4 = val8 4 := by decide +kernel
private theorem entry8_5 : fastPart .y .y 0 8 5 = val8 5 := by decide +kernel
private theorem entry8_6 : fastPart .y .y 0 8 6 = val8 6 := by decide +kernel
private theorem entry8_7 : fastPart .y .y 0 8 7 = val8 7 := by decide +kernel
private theorem entry8_8 : fastPart .y .y 0 8 8 = val8 8 := by decide +kernel
private theorem row8 (k:Fin 9):fastPart .y .y 0 8 k.val=val8 k.val:=by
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
  | 0=>-3896415141242847
  | 1=>-230466874268037451
  | 2=>-1848508109340315699
  | 3=>7584849148249007262
  | 4=>-5747689297657780057
  | 5=>-5747688872013244280
  | 6=>7584850248911714834
  | 7=>-1848507692558146019
  | 8=>-230466830308987079
  | 9=>-3896415141240061
  | _=>0
private theorem entry9_0 : fastPart .y .y 0 9 0 = val9 0 := by decide +kernel
private theorem entry9_1 : fastPart .y .y 0 9 1 = val9 1 := by decide +kernel
private theorem entry9_2 : fastPart .y .y 0 9 2 = val9 2 := by decide +kernel
private theorem entry9_3 : fastPart .y .y 0 9 3 = val9 3 := by decide +kernel
private theorem entry9_4 : fastPart .y .y 0 9 4 = val9 4 := by decide +kernel
private theorem entry9_5 : fastPart .y .y 0 9 5 = val9 5 := by decide +kernel
private theorem entry9_6 : fastPart .y .y 0 9 6 = val9 6 := by decide +kernel
private theorem entry9_7 : fastPart .y .y 0 9 7 = val9 7 := by decide +kernel
private theorem entry9_8 : fastPart .y .y 0 9 8 = val9 8 := by decide +kernel
private theorem entry9_9 : fastPart .y .y 0 9 9 = val9 9 := by decide +kernel
private theorem row9 (k:Fin 10):fastPart .y .y 0 9 k.val=val9 k.val:=by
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
  | 0=>164652155550157
  | 1=>10735021161314173
  | 2=>134767651552856837
  | 3=>-670477931637386030
  | 4=>1158423755268717002
  | 5=>-1780963186591747966
  | 6=>1158423967036485870
  | 7=>-670477725295442752
  | 8=>134767693978443872
  | 9=>10735023706047700
  | 10=>164652155553299
  | _=>0
private theorem entry10_0 : fastPart .y .y 0 10 0 = val10 0 := by decide +kernel
private theorem entry10_1 : fastPart .y .y 0 10 1 = val10 1 := by decide +kernel
private theorem entry10_2 : fastPart .y .y 0 10 2 = val10 2 := by decide +kernel
private theorem entry10_3 : fastPart .y .y 0 10 3 = val10 3 := by decide +kernel
private theorem entry10_4 : fastPart .y .y 0 10 4 = val10 4 := by decide +kernel
private theorem entry10_5 : fastPart .y .y 0 10 5 = val10 5 := by decide +kernel
private theorem entry10_6 : fastPart .y .y 0 10 6 = val10 6 := by decide +kernel
private theorem entry10_7 : fastPart .y .y 0 10 7 = val10 7 := by decide +kernel
private theorem entry10_8 : fastPart .y .y 0 10 8 = val10 8 := by decide +kernel
private theorem entry10_9 : fastPart .y .y 0 10 9 = val10 9 := by decide +kernel
private theorem entry10_10 : fastPart .y .y 0 10 10 = val10 10 := by decide +kernel
private theorem row10 (k:Fin 11):fastPart .y .y 0 10 k.val=val10 k.val:=by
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
theorem low_yy0:lowPrice .y .y 0=51064453523265865463918:=by
  have E (n:ℕ) (hn:n<11) (k:Fin (n+1)):fastPart .y .y 0 n k.val=vals n k.val:=by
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
      exact (fastPart_eq .y .y ⟨0,by decide⟩ n (Finset.mem_range.mp hn) k).symm.trans (E n (Finset.mem_range.mp hn) k)
    _=_:=by decide +kernel

end KS.Stability.RitzGram
