import KS.Stability.Ritz.GramFast
namespace KS.Stability.RitzGram
open ShotIntBox
set_option maxHeartbeats 0
set_option maxRecDepth 200000
private def val0 : ℕ→ℤ
  | 0=>0
  | _=>0
private theorem entry0_0 : fastPart .v .v 3 0 0 = val0 0 := by decide +kernel
private theorem row0 (k:Fin 1):fastPart .v .v 3 0 k.val=val0 k.val:=by
  fin_cases k
  · exact entry0_0
private def val1 : ℕ→ℤ
  | 0=>95613050071044531360940
  | 1=>95613050071044531360990
  | _=>0
private theorem entry1_0 : fastPart .v .v 3 1 0 = val1 0 := by decide +kernel
private theorem entry1_1 : fastPart .v .v 3 1 1 = val1 1 := by decide +kernel
private theorem row1 (k:Fin 2):fastPart .v .v 3 1 k.val=val1 k.val:=by
  fin_cases k
  · exact entry1_0
  · exact entry1_1
private def val2 : ℕ→ℤ
  | 0=>428114303012213756752179
  | 1=>8600364390383645201542
  | 2=>428114303012213756752288
  | _=>0
private theorem entry2_0 : fastPart .v .v 3 2 0 = val2 0 := by decide +kernel
private theorem entry2_1 : fastPart .v .v 3 2 1 = val2 1 := by decide +kernel
private theorem entry2_2 : fastPart .v .v 3 2 2 = val2 2 := by decide +kernel
private theorem row2 (k:Fin 3):fastPart .v .v 3 2 k.val=val2 k.val:=by
  fin_cases k
  · exact entry2_0
  · exact entry2_1
  · exact entry2_2
private def val3 : ℕ→ℤ
  | 0=>116516923803225948642556
  | 1=>-19066613605976234217208
  | 2=>-19066613604847041831362
  | 3=>116516923803225948642789
  | _=>0
private theorem entry3_0 : fastPart .v .v 3 3 0 = val3 0 := by decide +kernel
private theorem entry3_1 : fastPart .v .v 3 3 1 = val3 1 := by decide +kernel
private theorem entry3_2 : fastPart .v .v 3 3 2 = val3 2 := by decide +kernel
private theorem entry3_3 : fastPart .v .v 3 3 3 = val3 3 := by decide +kernel
private theorem row3 (k:Fin 4):fastPart .v .v 3 3 k.val=val3 k.val:=by
  fin_cases k
  · exact entry3_0
  · exact entry3_1
  · exact entry3_2
  · exact entry3_3
private def val4 : ℕ→ℤ
  | 0=>-17532359261416053994934
  | 1=>-2562740353270123148528
  | 2=>-2344466416279284470929
  | 3=>-2562740349857609485664
  | 4=>-17532359261416053994657
  | _=>0
private theorem entry4_0 : fastPart .v .v 3 4 0 = val4 0 := by decide +kernel
private theorem entry4_1 : fastPart .v .v 3 4 1 = val4 1 := by decide +kernel
private theorem entry4_2 : fastPart .v .v 3 4 2 = val4 2 := by decide +kernel
private theorem entry4_3 : fastPart .v .v 3 4 3 = val4 3 := by decide +kernel
private theorem entry4_4 : fastPart .v .v 3 4 4 = val4 4 := by decide +kernel
private theorem row4 (k:Fin 5):fastPart .v .v 3 4 k.val=val4 k.val:=by
  fin_cases k
  · exact entry4_0
  · exact entry4_1
  · exact entry4_2
  · exact entry4_3
  · exact entry4_4
private def val5 : ℕ→ℤ
  | 0=>-635376671307591675061
  | 1=>-3796715058064397054186
  | 2=>896821401816569558071
  | 3=>896821404134997799135
  | 4=>-3796715054286689555529
  | 5=>-635376671307591674792
  | _=>0
private theorem entry5_0 : fastPart .v .v 3 5 0 = val5 0 := by decide +kernel
private theorem entry5_1 : fastPart .v .v 3 5 1 = val5 1 := by decide +kernel
private theorem entry5_2 : fastPart .v .v 3 5 2 = val5 2 := by decide +kernel
private theorem entry5_3 : fastPart .v .v 3 5 3 = val5 3 := by decide +kernel
private theorem entry5_4 : fastPart .v .v 3 5 4 = val5 4 := by decide +kernel
private theorem entry5_5 : fastPart .v .v 3 5 5 = val5 5 := by decide +kernel
private theorem row5 (k:Fin 6):fastPart .v .v 3 5 k.val=val5 k.val:=by
  fin_cases k
  · exact entry5_0
  · exact entry5_1
  · exact entry5_2
  · exact entry5_3
  · exact entry5_4
  · exact entry5_5
private def val6 : ℕ→ℤ
  | 0=>70105266031121915495
  | 1=>775564726779844542146
  | 2=>-271935622961823462017
  | 3=>90995575628775642358
  | 4=>-271935619966266326301
  | 5=>775564728821618938990
  | 6=>70105266031121915758
  | _=>0
private theorem entry6_0 : fastPart .v .v 3 6 0 = val6 0 := by decide +kernel
private theorem entry6_1 : fastPart .v .v 3 6 1 = val6 1 := by decide +kernel
private theorem entry6_2 : fastPart .v .v 3 6 2 = val6 2 := by decide +kernel
private theorem entry6_3 : fastPart .v .v 3 6 3 = val6 3 := by decide +kernel
private theorem entry6_4 : fastPart .v .v 3 6 4 = val6 4 := by decide +kernel
private theorem entry6_5 : fastPart .v .v 3 6 5 = val6 5 := by decide +kernel
private theorem entry6_6 : fastPart .v .v 3 6 6 = val6 6 := by decide +kernel
private theorem row6 (k:Fin 7):fastPart .v .v 3 6 k.val=val6 k.val:=by
  fin_cases k
  · exact entry6_0
  · exact entry6_1
  · exact entry6_2
  · exact entry6_3
  · exact entry6_4
  · exact entry6_5
  · exact entry6_6
private def val7 : ℕ→ℤ
  | 0=>-2225206533404997905
  | 1=>-50520089359603337052
  | 2=>25397247898634904017
  | 3=>-45974106419702003236
  | 4=>-45974105747513749039
  | 5=>25397249293562971969
  | 6=>-50520088855926325350
  | 7=>-2225206533404997674
  | _=>0
private theorem entry7_0 : fastPart .v .v 3 7 0 = val7 0 := by decide +kernel
private theorem entry7_1 : fastPart .v .v 3 7 1 = val7 1 := by decide +kernel
private theorem entry7_2 : fastPart .v .v 3 7 2 = val7 2 := by decide +kernel
private theorem entry7_3 : fastPart .v .v 3 7 3 = val7 3 := by decide +kernel
private theorem entry7_4 : fastPart .v .v 3 7 4 = val7 4 := by decide +kernel
private theorem entry7_5 : fastPart .v .v 3 7 5 = val7 5 := by decide +kernel
private theorem entry7_6 : fastPart .v .v 3 7 6 = val7 6 := by decide +kernel
private theorem entry7_7 : fastPart .v .v 3 7 7 = val7 7 := by decide +kernel
private theorem row7 (k:Fin 8):fastPart .v .v 3 7 k.val=val7 k.val:=by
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
  | 0=>37814569925337793
  | 1=>1576428182754761471
  | 2=>-3709657119990076468
  | 3=>-8855170431442960840
  | 4=>-7811664064632598151
  | 5=>-8855169969810162273
  | 6=>-3709656808936056402
  | 7=>1576428237178628668
  | 8=>37814569925338000
  | _=>0
private theorem entry8_0 : fastPart .v .v 3 8 0 = val8 0 := by decide +kernel
private theorem entry8_1 : fastPart .v .v 3 8 1 = val8 1 := by decide +kernel
private theorem entry8_2 : fastPart .v .v 3 8 2 = val8 2 := by decide +kernel
private theorem entry8_3 : fastPart .v .v 3 8 3 = val8 3 := by decide +kernel
private theorem entry8_4 : fastPart .v .v 3 8 4 = val8 4 := by decide +kernel
private theorem entry8_5 : fastPart .v .v 3 8 5 = val8 5 := by decide +kernel
private theorem entry8_6 : fastPart .v .v 3 8 6 = val8 6 := by decide +kernel
private theorem entry8_7 : fastPart .v .v 3 8 7 = val8 7 := by decide +kernel
private theorem entry8_8 : fastPart .v .v 3 8 8 = val8 8 := by decide +kernel
private theorem row8 (k:Fin 9):fastPart .v .v 3 8 k.val=val8 k.val:=by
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
  | 0=>-193010538539156
  | 1=>-17776001682846163
  | 2=>440575669490353059
  | 3=>3596030176579889017
  | 4=>-2070289365506126977
  | 5=>-2070289308365300598
  | 6=>3596030305639935522
  | 7=>440575705669919343
  | 8=>-17775998038961866
  | 9=>-193010538538971
  | _=>0
private theorem entry9_0 : fastPart .v .v 3 9 0 = val9 0 := by decide +kernel
private theorem entry9_1 : fastPart .v .v 3 9 1 = val9 1 := by decide +kernel
private theorem entry9_2 : fastPart .v .v 3 9 2 = val9 2 := by decide +kernel
private theorem entry9_3 : fastPart .v .v 3 9 3 = val9 3 := by decide +kernel
private theorem entry9_4 : fastPart .v .v 3 9 4 = val9 4 := by decide +kernel
private theorem entry9_5 : fastPart .v .v 3 9 5 = val9 5 := by decide +kernel
private theorem entry9_6 : fastPart .v .v 3 9 6 = val9 6 := by decide +kernel
private theorem entry9_7 : fastPart .v .v 3 9 7 = val9 7 := by decide +kernel
private theorem entry9_8 : fastPart .v .v 3 9 8 = val9 8 := by decide +kernel
private theorem entry9_9 : fastPart .v .v 3 9 9 = val9 9 := by decide +kernel
private theorem row9 (k:Fin 10):fastPart .v .v 3 9 k.val=val9 k.val:=by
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
  | 0=>-10805990541556
  | 1=>-652162306475939
  | 2=>-33598440024437005
  | 3=>-387039755813230740
  | 4=>490097938435778196
  | 5=>-498088744172790770
  | 6=>490097962582621738
  | 7=>-387039736478602922
  | 8=>-33598437103675701
  | 9=>-652162135987783
  | 10=>-10805990541382
  | _=>0
private theorem entry10_0 : fastPart .v .v 3 10 0 = val10 0 := by decide +kernel
private theorem entry10_1 : fastPart .v .v 3 10 1 = val10 1 := by decide +kernel
private theorem entry10_2 : fastPart .v .v 3 10 2 = val10 2 := by decide +kernel
private theorem entry10_3 : fastPart .v .v 3 10 3 = val10 3 := by decide +kernel
private theorem entry10_4 : fastPart .v .v 3 10 4 = val10 4 := by decide +kernel
private theorem entry10_5 : fastPart .v .v 3 10 5 = val10 5 := by decide +kernel
private theorem entry10_6 : fastPart .v .v 3 10 6 = val10 6 := by decide +kernel
private theorem entry10_7 : fastPart .v .v 3 10 7 = val10 7 := by decide +kernel
private theorem entry10_8 : fastPart .v .v 3 10 8 = val10 8 := by decide +kernel
private theorem entry10_9 : fastPart .v .v 3 10 9 = val10 9 := by decide +kernel
private theorem entry10_10 : fastPart .v .v 3 10 10 = val10 10 := by decide +kernel
private theorem row10 (k:Fin 11):fastPart .v .v 3 10 k.val=val10 k.val:=by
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
theorem low_vv3:lowPrice .v .v 3=1202416128042560734710943:=by
  have E (n:ℕ) (hn:n<11) (k:Fin (n+1)):fastPart .v .v 3 n k.val=vals n k.val:=by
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
      exact (fastPart_eq .v .v ⟨3,by decide⟩ n (Finset.mem_range.mp hn) k).symm.trans (E n (Finset.mem_range.mp hn) k)
    _=_:=by decide +kernel

end KS.Stability.RitzGram
