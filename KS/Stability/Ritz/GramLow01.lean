import KS.Stability.Ritz.GramFast
namespace KS.Stability.RitzGram
open ShotIntBox
set_option maxHeartbeats 0
set_option maxRecDepth 200000
private def val0 : ℕ→ℤ
  | 0=>0
  | _=>0
private theorem entry0_0 : fastPart .v .v 0 0 0 = val0 0 := by decide +kernel
private theorem row0 (k:Fin 1):fastPart .v .v 0 0 k.val=val0 k.val:=by
  fin_cases k
  · exact entry0_0
private def val1 : ℕ→ℤ
  | 0=>-17902059553554843664645
  | 1=>-17902059553554843664578
  | _=>0
private theorem entry1_0 : fastPart .v .v 0 1 0 = val1 0 := by decide +kernel
private theorem entry1_1 : fastPart .v .v 0 1 1 = val1 1 := by decide +kernel
private theorem row1 (k:Fin 2):fastPart .v .v 0 1 k.val=val1 k.val:=by
  fin_cases k
  · exact entry1_0
  · exact entry1_1
private def val2 : ℕ→ℤ
  | 0=>122505556928992239384091
  | 1=>40455467692445685182932
  | 2=>122505556928992239384502
  | _=>0
private theorem entry2_0 : fastPart .v .v 0 2 0 = val2 0 := by decide +kernel
private theorem entry2_1 : fastPart .v .v 0 2 1 = val2 1 := by decide +kernel
private theorem entry2_2 : fastPart .v .v 0 2 2 = val2 2 := by decide +kernel
private theorem row2 (k:Fin 3):fastPart .v .v 0 2 k.val=val2 k.val:=by
  fin_cases k
  · exact entry2_0
  · exact entry2_1
  · exact entry2_2
private def val3 : ℕ→ℤ
  | 0=>100196293050994913456586
  | 1=>3204199368681955316633
  | 2=>3204199375905987750571
  | 3=>100196293050994913457980
  | _=>0
private theorem entry3_0 : fastPart .v .v 0 3 0 = val3 0 := by decide +kernel
private theorem entry3_1 : fastPart .v .v 0 3 1 = val3 1 := by decide +kernel
private theorem entry3_2 : fastPart .v .v 0 3 2 = val3 2 := by decide +kernel
private theorem entry3_3 : fastPart .v .v 0 3 3 = val3 3 := by decide +kernel
private theorem row3 (k:Fin 4):fastPart .v .v 0 3 k.val=val3 k.val:=by
  fin_cases k
  · exact entry3_0
  · exact entry3_1
  · exact entry3_2
  · exact entry3_3
private def val4 : ℕ→ℤ
  | 0=>-71671512980449629229077
  | 1=>-5804905434569498783190
  | 2=>20470484446565561112873
  | 3=>-5804905402158632146199
  | 4=>-71671512980449629225704
  | _=>0
private theorem entry4_0 : fastPart .v .v 0 4 0 = val4 0 := by decide +kernel
private theorem entry4_1 : fastPart .v .v 0 4 1 = val4 1 := by decide +kernel
private theorem entry4_2 : fastPart .v .v 0 4 2 = val4 2 := by decide +kernel
private theorem entry4_3 : fastPart .v .v 0 4 3 = val4 3 := by decide +kernel
private theorem entry4_4 : fastPart .v .v 0 4 4 = val4 4 := by decide +kernel
private theorem row4 (k:Fin 5):fastPart .v .v 0 4 k.val=val4 k.val:=by
  fin_cases k
  · exact entry4_0
  · exact entry4_1
  · exact entry4_2
  · exact entry4_3
  · exact entry4_4
private def val5 : ℕ→ℤ
  | 0=>11847447187299168773193
  | 1=>-11467897903494894879292
  | 2=>-9328933279389425662497
  | 3=>-9328933247852189855521
  | 4=>-11467897848356491170258
  | 5=>11847447187299168779745
  | _=>0
private theorem entry5_0 : fastPart .v .v 0 5 0 = val5 0 := by decide +kernel
private theorem entry5_1 : fastPart .v .v 0 5 1 = val5 1 := by decide +kernel
private theorem entry5_2 : fastPart .v .v 0 5 2 = val5 2 := by decide +kernel
private theorem entry5_3 : fastPart .v .v 0 5 3 = val5 3 := by decide +kernel
private theorem entry5_4 : fastPart .v .v 0 5 4 = val5 4 := by decide +kernel
private theorem entry5_5 : fastPart .v .v 0 5 5 = val5 5 := by decide +kernel
private theorem row5 (k:Fin 6):fastPart .v .v 0 5 k.val=val5 k.val:=by
  fin_cases k
  · exact entry5_0
  · exact entry5_1
  · exact entry5_2
  · exact entry5_3
  · exact entry5_4
  · exact entry5_5
private def val6 : ℕ→ℤ
  | 0=>-945172538557275609643
  | 1=>1985231401945749732561
  | 2=>-4487303817514587184290
  | 3=>-6557973984501809623105
  | 4=>-4487303758845054321131
  | 5=>1985231452527154233792
  | 6=>-945172538557275599370
  | _=>0
private theorem entry6_0 : fastPart .v .v 0 6 0 = val6 0 := by decide +kernel
private theorem entry6_1 : fastPart .v .v 0 6 1 = val6 1 := by decide +kernel
private theorem entry6_2 : fastPart .v .v 0 6 2 = val6 2 := by decide +kernel
private theorem entry6_3 : fastPart .v .v 0 6 3 = val6 3 := by decide +kernel
private theorem entry6_4 : fastPart .v .v 0 6 4 = val6 4 := by decide +kernel
private theorem entry6_5 : fastPart .v .v 0 6 5 = val6 5 := by decide +kernel
private theorem entry6_6 : fastPart .v .v 0 6 6 = val6 6 := by decide +kernel
private theorem row6 (k:Fin 7):fastPart .v .v 0 6 k.val=val6 k.val:=by
  fin_cases k
  · exact entry6_0
  · exact entry6_1
  · exact entry6_2
  · exact entry6_3
  · exact entry6_4
  · exact entry6_5
  · exact entry6_6
private def val7 : ℕ→ℤ
  | 0=>44599945300511352084
  | 1=>-219702235840771412145
  | 2=>-737232972910905075543
  | 3=>-1719470581965106701813
  | 4=>-1719470565700760599541
  | 5=>-737232933723245543425
  | 6=>-219702216476176176435
  | 7=>44599945300511366659
  | _=>0
private theorem entry7_0 : fastPart .v .v 0 7 0 = val7 0 := by decide +kernel
private theorem entry7_1 : fastPart .v .v 0 7 1 = val7 1 := by decide +kernel
private theorem entry7_2 : fastPart .v .v 0 7 2 = val7 2 := by decide +kernel
private theorem entry7_3 : fastPart .v .v 0 7 3 = val7 3 := by decide +kernel
private theorem entry7_4 : fastPart .v .v 0 7 4 = val7 4 := by decide +kernel
private theorem entry7_5 : fastPart .v .v 0 7 5 = val7 5 := by decide +kernel
private theorem entry7_6 : fastPart .v .v 0 7 6 = val7 6 := by decide +kernel
private theorem entry7_7 : fastPart .v .v 0 7 7 = val7 7 := by decide +kernel
private theorem row7 (k:Fin 8):fastPart .v .v 0 7 k.val=val7 k.val:=by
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
  | 0=>-1227791780494243808
  | 1=>22603069580086716175
  | 2=>287426837875731407586
  | 3=>-251860031058265212610
  | 4=>-455820086756127621905
  | 5=>-251860015823319345071
  | 6=>287426850833237508679
  | 7=>22603072834400990984
  | 8=>-1227791780494223784
  | _=>0
private theorem entry8_0 : fastPart .v .v 0 8 0 = val8 0 := by decide +kernel
private theorem entry8_1 : fastPart .v .v 0 8 1 = val8 1 := by decide +kernel
private theorem entry8_2 : fastPart .v .v 0 8 2 = val8 2 := by decide +kernel
private theorem entry8_3 : fastPart .v .v 0 8 3 = val8 3 := by decide +kernel
private theorem entry8_4 : fastPart .v .v 0 8 4 = val8 4 := by decide +kernel
private theorem entry8_5 : fastPart .v .v 0 8 5 = val8 5 := by decide +kernel
private theorem entry8_6 : fastPart .v .v 0 8 6 = val8 6 := by decide +kernel
private theorem entry8_7 : fastPart .v .v 0 8 7 = val8 7 := by decide +kernel
private theorem entry8_8 : fastPart .v .v 0 8 8 = val8 8 := by decide +kernel
private theorem row8 (k:Fin 9):fastPart .v .v 0 8 k.val=val8 k.val:=by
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
  | 0=>8286997958470021
  | 1=>-1879665440201407268
  | 2=>-34632351966455024615
  | 3=>98432937275205190844
  | 4=>-82519517700563999441
  | 5=>-82519515406846823993
  | 6=>98432943096636027931
  | 7=>-34632349749081228327
  | 8=>-1879665121543214596
  | 9=>8286997958496174
  | _=>0
private theorem entry9_0 : fastPart .v .v 0 9 0 = val9 0 := by decide +kernel
private theorem entry9_1 : fastPart .v .v 0 9 1 = val9 1 := by decide +kernel
private theorem entry9_2 : fastPart .v .v 0 9 2 = val9 2 := by decide +kernel
private theorem entry9_3 : fastPart .v .v 0 9 3 = val9 3 := by decide +kernel
private theorem entry9_4 : fastPart .v .v 0 9 4 = val9 4 := by decide +kernel
private theorem entry9_5 : fastPart .v .v 0 9 5 = val9 5 := by decide +kernel
private theorem entry9_6 : fastPart .v .v 0 9 6 = val9 6 := by decide +kernel
private theorem entry9_7 : fastPart .v .v 0 9 7 = val9 7 := by decide +kernel
private theorem entry9_8 : fastPart .v .v 0 9 8 = val9 8 := by decide +kernel
private theorem entry9_9 : fastPart .v .v 0 9 9 = val9 9 := by decide +kernel
private theorem row9 (k:Fin 10):fastPart .v .v 0 9 k.val=val9 k.val:=by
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
  | 0=>1024839181443340
  | 1=>118412147581091574
  | 2=>2617976281713466971
  | 3=>-6177748612341680650
  | 4=>12545565845871034307
  | 5=>-24116720050865835007
  | 6=>12545567104204996250
  | 7=>-6177747396670896065
  | 8=>2617976543808790577
  | 9=>118412168728306191
  | 10=>1024839181476304
  | _=>0
private theorem entry10_0 : fastPart .v .v 0 10 0 = val10 0 := by decide +kernel
private theorem entry10_1 : fastPart .v .v 0 10 1 = val10 1 := by decide +kernel
private theorem entry10_2 : fastPart .v .v 0 10 2 = val10 2 := by decide +kernel
private theorem entry10_3 : fastPart .v .v 0 10 3 = val10 3 := by decide +kernel
private theorem entry10_4 : fastPart .v .v 0 10 4 = val10 4 := by decide +kernel
private theorem entry10_5 : fastPart .v .v 0 10 5 = val10 5 := by decide +kernel
private theorem entry10_6 : fastPart .v .v 0 10 6 = val10 6 := by decide +kernel
private theorem entry10_7 : fastPart .v .v 0 10 7 = val10 7 := by decide +kernel
private theorem entry10_8 : fastPart .v .v 0 10 8 = val10 8 := by decide +kernel
private theorem entry10_9 : fastPart .v .v 0 10 9 = val10 9 := by decide +kernel
private theorem entry10_10 : fastPart .v .v 0 10 10 = val10 10 := by decide +kernel
private theorem row10 (k:Fin 11):fastPart .v .v 0 10 k.val=val10 k.val:=by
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
theorem low_vv0:lowPrice .v .v 0=284977228881440927813568:=by
  have E (n:ℕ) (hn:n<11) (k:Fin (n+1)):fastPart .v .v 0 n k.val=vals n k.val:=by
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
      exact (fastPart_eq .v .v ⟨0,by decide⟩ n (Finset.mem_range.mp hn) k).symm.trans (E n (Finset.mem_range.mp hn) k)
    _=_:=by decide +kernel

end KS.Stability.RitzGram
