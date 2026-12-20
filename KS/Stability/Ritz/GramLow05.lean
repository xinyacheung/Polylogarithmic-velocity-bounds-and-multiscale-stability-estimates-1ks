import KS.Stability.Ritz.GramFast
namespace KS.Stability.RitzGram
open ShotIntBox
set_option maxHeartbeats 0
set_option maxRecDepth 200000
private def val0 : ℕ→ℤ
  | 0=>0
  | _=>0
private theorem entry0_0 : fastPart .q .q 0 0 0 = val0 0 := by decide +kernel
private theorem row0 (k:Fin 1):fastPart .q .q 0 0 k.val=val0 k.val:=by
  fin_cases k
  · exact entry0_0
private def val1 : ℕ→ℤ
  | 0=>5777013915336237965
  | 1=>5777013915336238265
  | _=>0
private theorem entry1_0 : fastPart .q .q 0 1 0 = val1 0 := by decide +kernel
private theorem entry1_1 : fastPart .q .q 0 1 1 = val1 1 := by decide +kernel
private theorem row1 (k:Fin 2):fastPart .q .q 0 1 k.val=val1 k.val:=by
  fin_cases k
  · exact entry1_0
  · exact entry1_1
private def val2 : ℕ→ℤ
  | 0=>305577769744711140636808
  | 1=>195885415021236653664889
  | 2=>305577769744711140638335
  | _=>0
private theorem entry2_0 : fastPart .q .q 0 2 0 = val2 0 := by decide +kernel
private theorem entry2_1 : fastPart .q .q 0 2 1 = val2 1 := by decide +kernel
private theorem entry2_2 : fastPart .q .q 0 2 2 = val2 2 := by decide +kernel
private theorem row2 (k:Fin 3):fastPart .q .q 0 2 k.val=val2 k.val:=by
  fin_cases k
  · exact entry2_0
  · exact entry2_1
  · exact entry2_2
private def val3 : ℕ→ℤ
  | 0=>-124320752534087055986000
  | 1=>-104390447438663423879512
  | 2=>-104390447411736653591465
  | 3=>-124320752534087055982434
  | _=>0
private theorem entry3_0 : fastPart .q .q 0 3 0 = val3 0 := by decide +kernel
private theorem entry3_1 : fastPart .q .q 0 3 1 = val3 1 := by decide +kernel
private theorem entry3_2 : fastPart .q .q 0 3 2 = val3 2 := by decide +kernel
private theorem entry3_3 : fastPart .q .q 0 3 3 = val3 3 := by decide +kernel
private theorem row3 (k:Fin 4):fastPart .q .q 0 3 k.val=val3 k.val:=by
  fin_cases k
  · exact entry3_0
  · exact entry3_1
  · exact entry3_2
  · exact entry3_3
private def val4 : ℕ→ℤ
  | 0=>14962636321900247084905
  | 1=>-9009520033995574611324
  | 2=>-15955183269196265212106
  | 3=>-9009519923973114988066
  | 4=>14962636321900247091346
  | _=>0
private theorem entry4_0 : fastPart .q .q 0 4 0 = val4 0 := by decide +kernel
private theorem entry4_1 : fastPart .q .q 0 4 1 = val4 1 := by decide +kernel
private theorem entry4_2 : fastPart .q .q 0 4 2 = val4 2 := by decide +kernel
private theorem entry4_3 : fastPart .q .q 0 4 3 = val4 3 := by decide +kernel
private theorem entry4_4 : fastPart .q .q 0 4 4 = val4 4 := by decide +kernel
private theorem row4 (k:Fin 5):fastPart .q .q 0 4 k.val=val4 k.val:=by
  fin_cases k
  · exact entry4_0
  · exact entry4_1
  · exact entry4_2
  · exact entry4_3
  · exact entry4_4
private def val5 : ℕ→ℤ
  | 0=>-958363869307637673241
  | 1=>13369030057850165256593
  | 2=>12169418081880203437999
  | 3=>12169418162227382360934
  | 4=>13369030209741021043459
  | 5=>-958363869307637663277
  | _=>0
private theorem entry5_0 : fastPart .q .q 0 5 0 = val5 0 := by decide +kernel
private theorem entry5_1 : fastPart .q .q 0 5 1 = val5 1 := by decide +kernel
private theorem entry5_2 : fastPart .q .q 0 5 2 = val5 2 := by decide +kernel
private theorem entry5_3 : fastPart .q .q 0 5 3 = val5 3 := by decide +kernel
private theorem entry5_4 : fastPart .q .q 0 5 4 = val5 4 := by decide +kernel
private theorem entry5_5 : fastPart .q .q 0 5 5 = val5 5 := by decide +kernel
private theorem row5 (k:Fin 6):fastPart .q .q 0 5 k.val=val5 k.val:=by
  fin_cases k
  · exact entry5_0
  · exact entry5_1
  · exact entry5_2
  · exact entry5_3
  · exact entry5_4
  · exact entry5_5
private def val6 : ℕ→ℤ
  | 0=>25561167453938927580
  | 1=>-1983094878477586356337
  | 2=>2808474004115954927213
  | 3=>4313161175242942224708
  | 4=>2808474133081491441977
  | 5=>-1983094776767853067204
  | 6=>25561167453938940563
  | _=>0
private theorem entry6_0 : fastPart .q .q 0 6 0 = val6 0 := by decide +kernel
private theorem entry6_1 : fastPart .q .q 0 6 1 = val6 1 := by decide +kernel
private theorem entry6_2 : fastPart .q .q 0 6 2 = val6 2 := by decide +kernel
private theorem entry6_3 : fastPart .q .q 0 6 3 = val6 3 := by decide +kernel
private theorem entry6_4 : fastPart .q .q 0 6 4 = val6 4 := by decide +kernel
private theorem entry6_5 : fastPart .q .q 0 6 5 = val6 5 := by decide +kernel
private theorem entry6_6 : fastPart .q .q 0 6 6 = val6 6 := by decide +kernel
private theorem row6 (k:Fin 7):fastPart .q .q 0 6 k.val=val6 k.val:=by
  fin_cases k
  · exact entry6_0
  · exact entry6_1
  · exact entry6_2
  · exact entry6_3
  · exact entry6_4
  · exact entry6_5
  · exact entry6_6
private def val7 : ℕ→ℤ
  | 0=>1645712335176357024
  | 1=>181452550012496372861
  | 2=>-355985584297884656199
  | 3=>707679674454300029845
  | 4=>707679704276749945813
  | 5=>-355985508253499261357
  | 6=>181452580487309247194
  | 7=>1645712335176372694
  | _=>0
private theorem entry7_0 : fastPart .q .q 0 7 0 = val7 0 := by decide +kernel
private theorem entry7_1 : fastPart .q .q 0 7 1 = val7 1 := by decide +kernel
private theorem entry7_2 : fastPart .q .q 0 7 2 = val7 2 := by decide +kernel
private theorem entry7_3 : fastPart .q .q 0 7 3 = val7 3 := by decide +kernel
private theorem entry7_4 : fastPart .q .q 0 7 4 = val7 4 := by decide +kernel
private theorem entry7_5 : fastPart .q .q 0 7 5 = val7 5 := by decide +kernel
private theorem entry7_6 : fastPart .q .q 0 7 6 = val7 6 := by decide +kernel
private theorem entry7_7 : fastPart .q .q 0 7 7 = val7 7 := by decide +kernel
private theorem row7 (k:Fin 8):fastPart .q .q 0 7 k.val=val7 k.val:=by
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
  | 0=>-211343782806866975
  | 1=>-12415843841654470231
  | 2=>-8604849451421985734
  | 3=>1297674046998266696
  | 4=>186422392598043002743
  | 5=>1297698789878532816
  | 6=>-8604827047826731402
  | 7=>-12415839651199214792
  | 8=>-211343782806848140
  | _=>0
private theorem entry8_0 : fastPart .q .q 0 8 0 = val8 0 := by decide +kernel
private theorem entry8_1 : fastPart .q .q 0 8 1 = val8 1 := by decide +kernel
private theorem entry8_2 : fastPart .q .q 0 8 2 = val8 2 := by decide +kernel
private theorem entry8_3 : fastPart .q .q 0 8 3 = val8 3 := by decide +kernel
private theorem entry8_4 : fastPart .q .q 0 8 4 = val8 4 := by decide +kernel
private theorem entry8_5 : fastPart .q .q 0 8 5 = val8 5 := by decide +kernel
private theorem entry8_6 : fastPart .q .q 0 8 6 = val8 6 := by decide +kernel
private theorem entry8_7 : fastPart .q .q 0 8 7 = val8 7 := by decide +kernel
private theorem entry8_8 : fastPart .q .q 0 8 8 = val8 8 := by decide +kernel
private theorem row8 (k:Fin 9):fastPart .q .q 0 8 k.val=val8 k.val:=by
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
  | 0=>11889120135334987
  | 1=>670425765585520199
  | 2=>3340423603063532693
  | 3=>-27568262305171423593
  | 4=>22413466574344691119
  | 5=>22413469863126117118
  | 6=>-27568253774967460895
  | 7=>3340427051973911486
  | 8=>670426112718414883
  | 9=>11889120135356816
  | _=>0
private theorem entry9_0 : fastPart .q .q 0 9 0 = val9 0 := by decide +kernel
private theorem entry9_1 : fastPart .q .q 0 9 1 = val9 1 := by decide +kernel
private theorem entry9_2 : fastPart .q .q 0 9 2 = val9 2 := by decide +kernel
private theorem entry9_3 : fastPart .q .q 0 9 3 = val9 3 := by decide +kernel
private theorem entry9_4 : fastPart .q .q 0 9 4 = val9 4 := by decide +kernel
private theorem entry9_5 : fastPart .q .q 0 9 5 = val9 5 := by decide +kernel
private theorem entry9_6 : fastPart .q .q 0 9 6 = val9 6 := by decide +kernel
private theorem entry9_7 : fastPart .q .q 0 9 7 = val9 7 := by decide +kernel
private theorem entry9_8 : fastPart .q .q 0 9 8 = val9 8 := by decide +kernel
private theorem entry9_9 : fastPart .q .q 0 9 9 = val9 9 := by decide +kernel
private theorem row9 (k:Fin 10):fastPart .q .q 0 9 k.val=val9 k.val:=by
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
  | 0=>-451276753391163
  | 1=>-28990120978465470
  | 2=>-283774648796767734
  | 3=>2773520269058546928
  | 4=>-5635805108144625331
  | 5=>7724323046831298085
  | 6=>-5635803484879421188
  | 7=>2773521886040041142
  | 8=>-283774298926951169
  | 9=>-28990101012154011
  | 10=>-451276753366416
  | _=>0
private theorem entry10_0 : fastPart .q .q 0 10 0 = val10 0 := by decide +kernel
private theorem entry10_1 : fastPart .q .q 0 10 1 = val10 1 := by decide +kernel
private theorem entry10_2 : fastPart .q .q 0 10 2 = val10 2 := by decide +kernel
private theorem entry10_3 : fastPart .q .q 0 10 3 = val10 3 := by decide +kernel
private theorem entry10_4 : fastPart .q .q 0 10 4 = val10 4 := by decide +kernel
private theorem entry10_5 : fastPart .q .q 0 10 5 = val10 5 := by decide +kernel
private theorem entry10_6 : fastPart .q .q 0 10 6 = val10 6 := by decide +kernel
private theorem entry10_7 : fastPart .q .q 0 10 7 = val10 7 := by decide +kernel
private theorem entry10_8 : fastPart .q .q 0 10 8 = val10 8 := by decide +kernel
private theorem entry10_9 : fastPart .q .q 0 10 9 = val10 9 := by decide +kernel
private theorem entry10_10 : fastPart .q .q 0 10 10 = val10 10 := by decide +kernel
private theorem row10 (k:Fin 11):fastPart .q .q 0 10 k.val=val10 k.val:=by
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
theorem low_qq0:lowPrice .q .q 0=401971616586980937973915:=by
  have E (n:ℕ) (hn:n<11) (k:Fin (n+1)):fastPart .q .q 0 n k.val=vals n k.val:=by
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
      exact (fastPart_eq .q .q ⟨0,by decide⟩ n (Finset.mem_range.mp hn) k).symm.trans (E n (Finset.mem_range.mp hn) k)
    _=_:=by decide +kernel

end KS.Stability.RitzGram
