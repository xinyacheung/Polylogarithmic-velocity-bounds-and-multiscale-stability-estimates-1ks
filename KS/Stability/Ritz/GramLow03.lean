import KS.Stability.Ritz.GramFast
namespace KS.Stability.RitzGram
open ShotIntBox
set_option maxHeartbeats 0
set_option maxRecDepth 200000
private def val0 : ℕ→ℤ
  | 0=>0
  | _=>0
private theorem entry0_0 : fastPart .t .y 1 0 0 = val0 0 := by decide +kernel
private theorem row0 (k:Fin 1):fastPart .t .y 1 0 k.val=val0 k.val:=by
  fin_cases k
  · exact entry0_0
private def val1 : ℕ→ℤ
  | 0=>-5052163632730462694156
  | 1=>-5052163632730462693996
  | _=>0
private theorem entry1_0 : fastPart .t .y 1 1 0 = val1 0 := by decide +kernel
private theorem entry1_1 : fastPart .t .y 1 1 1 = val1 1 := by decide +kernel
private theorem row1 (k:Fin 2):fastPart .t .y 1 1 k.val=val1 k.val:=by
  fin_cases k
  · exact entry1_0
  · exact entry1_1
private def val2 : ℕ→ℤ
  | 0=>-10034950839945759109379
  | 1=>37884583205313216318924
  | 2=>-10034950839945759109171
  | _=>0
private theorem entry2_0 : fastPart .t .y 1 2 0 = val2 0 := by decide +kernel
private theorem entry2_1 : fastPart .t .y 1 2 1 = val2 1 := by decide +kernel
private theorem entry2_2 : fastPart .t .y 1 2 2 = val2 2 := by decide +kernel
private theorem row2 (k:Fin 3):fastPart .t .y 1 2 k.val=val2 k.val:=by
  fin_cases k
  · exact entry2_0
  · exact entry2_1
  · exact entry2_2
private def val3 : ℕ→ℤ
  | 0=>-6008414105408118452349
  | 1=>1976706959198455002357
  | 2=>1976706963042497403475
  | 3=>-6008414105408118452101
  | _=>0
private theorem entry3_0 : fastPart .t .y 1 3 0 = val3 0 := by decide +kernel
private theorem entry3_1 : fastPart .t .y 1 3 1 = val3 1 := by decide +kernel
private theorem entry3_2 : fastPart .t .y 1 3 2 = val3 2 := by decide +kernel
private theorem entry3_3 : fastPart .t .y 1 3 3 = val3 3 := by decide +kernel
private theorem row3 (k:Fin 4):fastPart .t .y 1 3 k.val=val3 k.val:=by
  fin_cases k
  · exact entry3_0
  · exact entry3_1
  · exact entry3_2
  · exact entry3_3
private def val4 : ℕ→ℤ
  | 0=>507614722017053814750
  | 1=>151040967867850032036
  | 2=>-106341532580943769560
  | 3=>151040976381924394544
  | 4=>507614722017053815021
  | _=>0
private theorem entry4_0 : fastPart .t .y 1 4 0 = val4 0 := by decide +kernel
private theorem entry4_1 : fastPart .t .y 1 4 1 = val4 1 := by decide +kernel
private theorem entry4_2 : fastPart .t .y 1 4 2 = val4 2 := by decide +kernel
private theorem entry4_3 : fastPart .t .y 1 4 3 = val4 3 := by decide +kernel
private theorem entry4_4 : fastPart .t .y 1 4 4 = val4 4 := by decide +kernel
private theorem row4 (k:Fin 5):fastPart .t .y 1 4 k.val=val4 k.val:=by
  fin_cases k
  · exact entry4_0
  · exact entry4_1
  · exact entry4_2
  · exact entry4_3
  · exact entry4_4
private def val5 : ℕ→ℤ
  | 0=>25762744667682741678
  | 1=>282165831828631362536
  | 2=>70023411576151036953
  | 3=>70023416761658053916
  | 4=>282165839203910600941
  | 5=>25762744667682741950
  | _=>0
private theorem entry5_0 : fastPart .t .y 1 5 0 = val5 0 := by decide +kernel
private theorem entry5_1 : fastPart .t .y 1 5 1 = val5 1 := by decide +kernel
private theorem entry5_2 : fastPart .t .y 1 5 2 = val5 2 := by decide +kernel
private theorem entry5_3 : fastPart .t .y 1 5 3 = val5 3 := by decide +kernel
private theorem entry5_4 : fastPart .t .y 1 5 4 = val5 4 := by decide +kernel
private theorem entry5_5 : fastPart .t .y 1 5 5 = val5 5 := by decide +kernel
private theorem row5 (k:Fin 6):fastPart .t .y 1 5 k.val=val5 k.val:=by
  fin_cases k
  · exact entry5_0
  · exact entry5_1
  · exact entry5_2
  · exact entry5_3
  · exact entry5_4
  · exact entry5_5
private def val6 : ℕ→ℤ
  | 0=>-3386265037122781279
  | 1=>-41797309411077705170
  | 2=>31085684466786817513
  | 3=>31272920205415564725
  | 4=>31085690003679641367
  | 5=>-41797306188795583236
  | 6=>-3386265037122781047
  | _=>0
private theorem entry6_0 : fastPart .t .y 1 6 0 = val6 0 := by decide +kernel
private theorem entry6_1 : fastPart .t .y 1 6 1 = val6 1 := by decide +kernel
private theorem entry6_2 : fastPart .t .y 1 6 2 = val6 2 := by decide +kernel
private theorem entry6_3 : fastPart .t .y 1 6 3 = val6 3 := by decide +kernel
private theorem entry6_4 : fastPart .t .y 1 6 4 = val6 4 := by decide +kernel
private theorem entry6_5 : fastPart .t .y 1 6 5 = val6 5 := by decide +kernel
private theorem entry6_6 : fastPart .t .y 1 6 6 = val6 6 := by decide +kernel
private theorem row6 (k:Fin 7):fastPart .t .y 1 6 k.val=val6 k.val:=by
  fin_cases k
  · exact entry6_0
  · exact entry6_1
  · exact entry6_2
  · exact entry6_3
  · exact entry6_4
  · exact entry6_5
  · exact entry6_6
private def val7 : ℕ→ℤ
  | 0=>155825699228697136
  | 1=>3071890870150390062
  | 2=>-5465710909354829135
  | 3=>6043001782751856537
  | 4=>6043002959733107360
  | 5=>-5465708575358698398
  | 6=>3071891533243234872
  | 7=>155825699228697334
  | _=>0
private theorem entry7_0 : fastPart .t .y 1 7 0 = val7 0 := by decide +kernel
private theorem entry7_1 : fastPart .t .y 1 7 1 = val7 1 := by decide +kernel
private theorem entry7_2 : fastPart .t .y 1 7 2 = val7 2 := by decide +kernel
private theorem entry7_3 : fastPart .t .y 1 7 3 = val7 3 := by decide +kernel
private theorem entry7_4 : fastPart .t .y 1 7 4 = val7 4 := by decide +kernel
private theorem entry7_5 : fastPart .t .y 1 7 5 = val7 5 := by decide +kernel
private theorem entry7_6 : fastPart .t .y 1 7 6 = val7 6 := by decide +kernel
private theorem entry7_7 : fastPart .t .y 1 7 7 = val7 7 := by decide +kernel
private theorem row7 (k:Fin 8):fastPart .t .y 1 7 k.val=val7 k.val:=by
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
  | 0=>-4358971470827798
  | 1=>-134593167074510609
  | 2=>411083088785339113
  | 3=>55306386052801203
  | 4=>1480885987583653254
  | 5=>55307095257523423
  | 6=>411083605068631142
  | 7=>-134593101705356565
  | 8=>-4358971470827613
  | _=>0
private theorem entry8_0 : fastPart .t .y 1 8 0 = val8 0 := by decide +kernel
private theorem entry8_1 : fastPart .t .y 1 8 1 = val8 1 := by decide +kernel
private theorem entry8_2 : fastPart .t .y 1 8 2 = val8 2 := by decide +kernel
private theorem entry8_3 : fastPart .t .y 1 8 3 = val8 3 := by decide +kernel
private theorem entry8_4 : fastPart .t .y 1 8 4 = val8 4 := by decide +kernel
private theorem entry8_5 : fastPart .t .y 1 8 5 = val8 5 := by decide +kernel
private theorem entry8_6 : fastPart .t .y 1 8 6 = val8 6 := by decide +kernel
private theorem entry8_7 : fastPart .t .y 1 8 7 = val8 7 := by decide +kernel
private theorem entry8_8 : fastPart .t .y 1 8 8 = val8 8 := by decide +kernel
private theorem row8 (k:Fin 9):fastPart .t .y 1 8 k.val=val8 k.val:=by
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
  | 0=>77373991924532
  | 1=>3586672047213136
  | 2=>-26338381383050701
  | 3=>-266692593597695228
  | 4=>191060706454628164
  | 5=>191060794043704761
  | 6=>-266692407803063661
  | 7=>-26338320636615211
  | 8=>3586676075415686
  | 9=>77373991924698
  | _=>0
private theorem entry9_0 : fastPart .t .y 1 9 0 = val9 0 := by decide +kernel
private theorem entry9_1 : fastPart .t .y 1 9 1 = val9 1 := by decide +kernel
private theorem entry9_2 : fastPart .t .y 1 9 2 = val9 2 := by decide +kernel
private theorem entry9_3 : fastPart .t .y 1 9 3 = val9 3 := by decide +kernel
private theorem entry9_4 : fastPart .t .y 1 9 4 = val9 4 := by decide +kernel
private theorem entry9_5 : fastPart .t .y 1 9 5 = val9 5 := by decide +kernel
private theorem entry9_6 : fastPart .t .y 1 9 6 = val9 6 := by decide +kernel
private theorem entry9_7 : fastPart .t .y 1 9 7 = val9 7 := by decide +kernel
private theorem entry9_8 : fastPart .t .y 1 9 8 = val9 8 := by decide +kernel
private theorem entry9_9 : fastPart .t .y 1 9 9 = val9 9 := by decide +kernel
private theorem row9 (k:Fin 10):fastPart .t .y 1 9 k.val=val9 k.val:=by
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
  | 0=>-536100368657
  | 1=>-40435628919163
  | 2=>1750609982802488
  | 3=>31095228430351087
  | 4=>-55325411292506216
  | 5=>62615495635162716
  | 6=>-55325377943188019
  | 7=>31095256007419951
  | 8=>1750614660309407
  | 9=>-40435451149642
  | 10=>-536100368509
  | _=>0
private theorem entry10_0 : fastPart .t .y 1 10 0 = val10 0 := by decide +kernel
private theorem entry10_1 : fastPart .t .y 1 10 1 = val10 1 := by decide +kernel
private theorem entry10_2 : fastPart .t .y 1 10 2 = val10 2 := by decide +kernel
private theorem entry10_3 : fastPart .t .y 1 10 3 = val10 3 := by decide +kernel
private theorem entry10_4 : fastPart .t .y 1 10 4 = val10 4 := by decide +kernel
private theorem entry10_5 : fastPart .t .y 1 10 5 = val10 5 := by decide +kernel
private theorem entry10_6 : fastPart .t .y 1 10 6 = val10 6 := by decide +kernel
private theorem entry10_7 : fastPart .t .y 1 10 7 = val10 7 := by decide +kernel
private theorem entry10_8 : fastPart .t .y 1 10 8 = val10 8 := by decide +kernel
private theorem entry10_9 : fastPart .t .y 1 10 9 = val10 9 := by decide +kernel
private theorem entry10_10 : fastPart .t .y 1 10 10 = val10 10 := by decide +kernel
private theorem row10 (k:Fin 11):fastPart .t .y 1 10 k.val=val10 k.val:=by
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
theorem low_ty1:lowPrice .t .y 1=1626457708171939024179:=by
  have E (n:ℕ) (hn:n<11) (k:Fin (n+1)):fastPart .t .y 1 n k.val=vals n k.val:=by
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
      exact (fastPart_eq .t .y ⟨1,by decide⟩ n (Finset.mem_range.mp hn) k).symm.trans (E n (Finset.mem_range.mp hn) k)
    _=_:=by decide +kernel

end KS.Stability.RitzGram
