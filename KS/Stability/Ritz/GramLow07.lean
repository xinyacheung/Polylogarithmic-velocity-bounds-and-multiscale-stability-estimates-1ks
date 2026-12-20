import KS.Stability.Ritz.GramFast
namespace KS.Stability.RitzGram
open ShotIntBox
set_option maxHeartbeats 0
set_option maxRecDepth 200000
private def val0 : ℕ→ℤ
  | 0=>0
  | _=>0
private theorem entry0_0 : fastPart .v .v 2 0 0 = val0 0 := by decide +kernel
private theorem row0 (k:Fin 1):fastPart .v .v 2 0 k.val=val0 k.val:=by
  fin_cases k
  · exact entry0_0
private def val1 : ℕ→ℤ
  | 0=>24727867148414312335209
  | 1=>24727867148414312335237
  | _=>0
private theorem entry1_0 : fastPart .v .v 2 1 0 = val1 0 := by decide +kernel
private theorem entry1_1 : fastPart .v .v 2 1 1 = val1 1 := by decide +kernel
private theorem row1 (k:Fin 2):fastPart .v .v 2 1 k.val=val1 k.val:=by
  fin_cases k
  · exact entry1_0
  · exact entry1_1
private def val2 : ℕ→ℤ
  | 0=>198421885701462091912049
  | 1=>-3318300240217011388905
  | 2=>198421885701462091912137
  | _=>0
private theorem entry2_0 : fastPart .v .v 2 2 0 = val2 0 := by decide +kernel
private theorem entry2_1 : fastPart .v .v 2 2 1 = val2 1 := by decide +kernel
private theorem entry2_2 : fastPart .v .v 2 2 2 = val2 2 := by decide +kernel
private theorem row2 (k:Fin 3):fastPart .v .v 2 2 k.val=val2 k.val:=by
  fin_cases k
  · exact entry2_0
  · exact entry2_1
  · exact entry2_2
private def val3 : ℕ→ℤ
  | 0=>74949630116379790859434
  | 1=>-13291961053033155487404
  | 2=>-13291961051813384979058
  | 3=>74949630116379790859670
  | _=>0
private theorem entry3_0 : fastPart .v .v 2 3 0 = val3 0 := by decide +kernel
private theorem entry3_1 : fastPart .v .v 2 3 1 = val3 1 := by decide +kernel
private theorem entry3_2 : fastPart .v .v 2 3 2 = val3 2 := by decide +kernel
private theorem entry3_3 : fastPart .v .v 2 3 3 = val3 3 := by decide +kernel
private theorem row3 (k:Fin 4):fastPart .v .v 2 3 k.val=val3 k.val:=by
  fin_cases k
  · exact entry3_0
  · exact entry3_1
  · exact entry3_2
  · exact entry3_3
private def val4 : ℕ→ℤ
  | 0=>-20317313049604180376000
  | 1=>-1737026533175692910246
  | 2=>-162804788661027182378
  | 3=>-1737026528935645828491
  | 4=>-20317313049604180375670
  | _=>0
private theorem entry4_0 : fastPart .v .v 2 4 0 = val4 0 := by decide +kernel
private theorem entry4_1 : fastPart .v .v 2 4 1 = val4 1 := by decide +kernel
private theorem entry4_2 : fastPart .v .v 2 4 2 = val4 2 := by decide +kernel
private theorem entry4_3 : fastPart .v .v 2 4 3 = val4 3 := by decide +kernel
private theorem entry4_4 : fastPart .v .v 2 4 4 = val4 4 := by decide +kernel
private theorem row4 (k:Fin 5):fastPart .v .v 2 4 k.val=val4 k.val:=by
  fin_cases k
  · exact entry4_0
  · exact entry4_1
  · exact entry4_2
  · exact entry4_3
  · exact entry4_4
private def val5 : ℕ→ℤ
  | 0=>297563638137083384256
  | 1=>-4007078540713821076679
  | 2=>-233911653504935603624
  | 3=>-233911650209928770412
  | 4=>-4007078535335546424193
  | 5=>297563638137083384711
  | _=>0
private theorem entry5_0 : fastPart .v .v 2 5 0 = val5 0 := by decide +kernel
private theorem entry5_1 : fastPart .v .v 2 5 1 = val5 1 := by decide +kernel
private theorem entry5_2 : fastPart .v .v 2 5 2 = val5 2 := by decide +kernel
private theorem entry5_3 : fastPart .v .v 2 5 3 = val5 3 := by decide +kernel
private theorem entry5_4 : fastPart .v .v 2 5 4 = val5 4 := by decide +kernel
private theorem entry5_5 : fastPart .v .v 2 5 5 = val5 5 := by decide +kernel
private theorem row5 (k:Fin 6):fastPart .v .v 2 5 k.val=val5 k.val:=by
  fin_cases k
  · exact entry5_0
  · exact entry5_1
  · exact entry5_2
  · exact entry5_3
  · exact entry5_4
  · exact entry5_5
private def val6 : ℕ→ℤ
  | 0=>55483020462525522367
  | 1=>925515711602125398432
  | 2=>-520473280101329426436
  | 3=>-372592435482555811833
  | 4=>-520473275219016757888
  | 5=>925515715138348129462
  | 6=>55483020462525522839
  | _=>0
private theorem entry6_0 : fastPart .v .v 2 6 0 = val6 0 := by decide +kernel
private theorem entry6_1 : fastPart .v .v 2 6 1 = val6 1 := by decide +kernel
private theorem entry6_2 : fastPart .v .v 2 6 2 = val6 2 := by decide +kernel
private theorem entry6_3 : fastPart .v .v 2 6 3 = val6 3 := by decide +kernel
private theorem entry6_4 : fastPart .v .v 2 6 4 = val6 4 := by decide +kernel
private theorem entry6_5 : fastPart .v .v 2 6 5 = val6 5 := by decide +kernel
private theorem entry6_6 : fastPart .v .v 2 6 6 = val6 6 := by decide +kernel
private theorem row6 (k:Fin 7):fastPart .v .v 2 6 k.val=val6 k.val:=by
  fin_cases k
  · exact entry6_0
  · exact entry6_1
  · exact entry6_2
  · exact entry6_3
  · exact entry6_4
  · exact entry6_5
  · exact entry6_6
private def val7 : ℕ→ℤ
  | 0=>-3710223919685201473
  | 1=>-84729035684055953556
  | 2=>39106452271110318958
  | 3=>-128247773797827700044
  | 4=>-128247772680272255882
  | 5=>39106454846552303685
  | 6=>-84729034744931406844
  | 7=>-3710223919685200965
  | _=>0
private theorem entry7_0 : fastPart .v .v 2 7 0 = val7 0 := by decide +kernel
private theorem entry7_1 : fastPart .v .v 2 7 1 = val7 1 := by decide +kernel
private theorem entry7_2 : fastPart .v .v 2 7 2 = val7 2 := by decide +kernel
private theorem entry7_3 : fastPart .v .v 2 7 3 = val7 3 := by decide +kernel
private theorem entry7_4 : fastPart .v .v 2 7 4 = val7 4 := by decide +kernel
private theorem entry7_5 : fastPart .v .v 2 7 5 = val7 5 := by decide +kernel
private theorem entry7_6 : fastPart .v .v 2 7 6 = val7 6 := by decide +kernel
private theorem entry7_7 : fastPart .v .v 2 7 7 = val7 7 := by decide +kernel
private theorem row7 (k:Fin 8):fastPart .v .v 2 7 k.val=val7 k.val:=by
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
  | 0=>132277302971860544
  | 1=>4524163605618032437
  | 2=>1494738433418205235
  | 3=>-9954723598184928161
  | 4=>-29655258814011110631
  | 5=>-9954722731838535218
  | 6=>1494739099919830321
  | 7=>4524163725260003412
  | 8=>132277302971861078
  | _=>0
private theorem entry8_0 : fastPart .v .v 2 8 0 = val8 0 := by decide +kernel
private theorem entry8_1 : fastPart .v .v 2 8 1 = val8 1 := by decide +kernel
private theorem entry8_2 : fastPart .v .v 2 8 2 = val8 2 := by decide +kernel
private theorem entry8_3 : fastPart .v .v 2 8 3 = val8 3 := by decide +kernel
private theorem entry8_4 : fastPart .v .v 2 8 4 = val8 4 := by decide +kernel
private theorem entry8_5 : fastPart .v .v 2 8 5 = val8 5 := by decide +kernel
private theorem entry8_6 : fastPart .v .v 2 8 6 = val8 6 := by decide +kernel
private theorem entry8_7 : fastPart .v .v 2 8 7 = val8 7 := by decide +kernel
private theorem entry8_8 : fastPart .v .v 2 8 8 = val8 8 := by decide +kernel
private theorem row8 (k:Fin 9):fastPart .v .v 2 8 k.val=val8 k.val:=by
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
  | 0=>-3275713191929554
  | 1=>-161058094221912028
  | 2=>-223683449083503123
  | 3=>7087286804682673911
  | 4=>-4615356149028371081
  | 5=>-4615356033480141152
  | 6=>7087287077548990731
  | 7=>-223683362971857078
  | 8=>-161058085477941186
  | 9=>-3275713191928993
  | _=>0
private theorem entry9_0 : fastPart .v .v 2 9 0 = val9 0 := by decide +kernel
private theorem entry9_1 : fastPart .v .v 2 9 1 = val9 1 := by decide +kernel
private theorem entry9_2 : fastPart .v .v 2 9 2 = val9 2 := by decide +kernel
private theorem entry9_3 : fastPart .v .v 2 9 3 = val9 3 := by decide +kernel
private theorem entry9_4 : fastPart .v .v 2 9 4 = val9 4 := by decide +kernel
private theorem entry9_5 : fastPart .v .v 2 9 5 = val9 5 := by decide +kernel
private theorem entry9_6 : fastPart .v .v 2 9 6 = val9 6 := by decide +kernel
private theorem entry9_7 : fastPart .v .v 2 9 7 = val9 7 := by decide +kernel
private theorem entry9_8 : fastPart .v .v 2 9 8 = val9 8 := by decide +kernel
private theorem entry9_9 : fastPart .v .v 2 9 9 = val9 9 := by decide +kernel
private theorem row9 (k:Fin 10):fastPart .v .v 2 9 k.val=val9 k.val:=by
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
  | 0=>57701191750774
  | 1=>3974701172313137
  | 2=>3972571166085229
  | 3=>-768742351989262523
  | 4=>1129116607645871616
  | 5=>-1380524759745983125
  | 6=>1129116658724300791
  | 7=>-768742304772554461
  | 8=>3972578772066318
  | 9=>3974701644949974
  | 10=>57701191751354
  | _=>0
private theorem entry10_0 : fastPart .v .v 2 10 0 = val10 0 := by decide +kernel
private theorem entry10_1 : fastPart .v .v 2 10 1 = val10 1 := by decide +kernel
private theorem entry10_2 : fastPart .v .v 2 10 2 = val10 2 := by decide +kernel
private theorem entry10_3 : fastPart .v .v 2 10 3 = val10 3 := by decide +kernel
private theorem entry10_4 : fastPart .v .v 2 10 4 = val10 4 := by decide +kernel
private theorem entry10_5 : fastPart .v .v 2 10 5 = val10 5 := by decide +kernel
private theorem entry10_6 : fastPart .v .v 2 10 6 = val10 6 := by decide +kernel
private theorem entry10_7 : fastPart .v .v 2 10 7 = val10 7 := by decide +kernel
private theorem entry10_8 : fastPart .v .v 2 10 8 = val10 8 := by decide +kernel
private theorem entry10_9 : fastPart .v .v 2 10 9 = val10 9 := by decide +kernel
private theorem entry10_10 : fastPart .v .v 2 10 10 = val10 10 := by decide +kernel
private theorem row10 (k:Fin 11):fastPart .v .v 2 10 k.val=val10 k.val:=by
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
theorem low_vv2:lowPrice .v .v 2=514297765568624584649013:=by
  have E (n:ℕ) (hn:n<11) (k:Fin (n+1)):fastPart .v .v 2 n k.val=vals n k.val:=by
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
      exact (fastPart_eq .v .v ⟨2,by decide⟩ n (Finset.mem_range.mp hn) k).symm.trans (E n (Finset.mem_range.mp hn) k)
    _=_:=by decide +kernel

end KS.Stability.RitzGram
