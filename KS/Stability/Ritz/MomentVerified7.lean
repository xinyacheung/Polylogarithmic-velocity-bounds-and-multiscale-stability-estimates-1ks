import KS.Stability.Ritz.MomentVerified0
import KS.Stability.Ritz.MomentVerified1
import KS.Stability.Ritz.MomentVerified2
import KS.Stability.Ritz.MomentVerified3
import KS.Stability.Ritz.MomentVerified4
import KS.Stability.Ritz.MomentVerified5
import KS.Stability.Ritz.MomentVerified6
import KS.Stability.Ritz.MomentRows7
namespace KS.Stability.RitzMomentRows
open ShotIntBox
set_option maxHeartbeats 15000000
set_option maxRecDepth 200000
theorem row28 (k : Fin 29) : dataOsc28 k.val=ritzOsc 28 k.val ∧ dataW28 k.val=ritzW 28 k.val ∧ validMoments 28 k.val (quot28 k.val)=true ∧ dataX28 k.val=ritzX (quot28 k.val) 28 k.val ∧ dataY28 k.val=ritzY (quot28 k.val) 28 k.val ∧ dataZ28 k.val=ritzZ (quot28 k.val) 28 k.val := by
  fin_cases k <;> decide +kernel
theorem row29 (k : Fin 30) : dataOsc29 k.val=ritzOsc 29 k.val ∧ dataW29 k.val=ritzW 29 k.val ∧ validMoments 29 k.val (quot29 k.val)=true ∧ dataX29 k.val=ritzX (quot29 k.val) 29 k.val ∧ dataY29 k.val=ritzY (quot29 k.val) 29 k.val ∧ dataZ29 k.val=ritzZ (quot29 k.val) 29 k.val := by
  fin_cases k <;> decide +kernel
theorem row30 (k : Fin 31) : dataOsc30 k.val=ritzOsc 30 k.val ∧ dataW30 k.val=ritzW 30 k.val ∧ validMoments 30 k.val (quot30 k.val)=true ∧ dataX30 k.val=ritzX (quot30 k.val) 30 k.val ∧ dataY30 k.val=ritzY (quot30 k.val) 30 k.val ∧ dataZ30 k.val=ritzZ (quot30 k.val) 30 k.val := by
  fin_cases k <;> decide +kernel
theorem row31 (k : Fin 32) : dataOsc31 k.val=ritzOsc 31 k.val ∧ dataW31 k.val=ritzW 31 k.val ∧ validMoments 31 k.val (quot31 k.val)=true ∧ dataX31 k.val=ritzX (quot31 k.val) 31 k.val ∧ dataY31 k.val=ritzY (quot31 k.val) 31 k.val ∧ dataZ31 k.val=ritzZ (quot31 k.val) 31 k.val := by
  fin_cases k <;> decide +kernel
theorem row32 (k : Fin 33) : dataOsc32 k.val=ritzOsc 32 k.val ∧ dataW32 k.val=ritzW 32 k.val ∧ validMoments 32 k.val (quot32 k.val)=true ∧ dataX32 k.val=ritzX (quot32 k.val) 32 k.val ∧ dataY32 k.val=ritzY (quot32 k.val) 32 k.val ∧ dataZ32 k.val=ritzZ (quot32 k.val) 32 k.val := by
  fin_cases k <;> decide +kernel
structure StoredMoment where
  q : RitzMomentQuotients
  osc : ShotIntBox
  x : ShotIntBox
  y : ShotIntBox
  z : ShotIntBox
  w : ShotIntBox
def storedMoment : ℕ→ℕ→StoredMoment
  | 0, k => ⟨quot0 k,dataOsc0 k,dataX0 k,dataY0 k,dataZ0 k,dataW0 k⟩
  | 1, k => ⟨quot1 k,dataOsc1 k,dataX1 k,dataY1 k,dataZ1 k,dataW1 k⟩
  | 2, k => ⟨quot2 k,dataOsc2 k,dataX2 k,dataY2 k,dataZ2 k,dataW2 k⟩
  | 3, k => ⟨quot3 k,dataOsc3 k,dataX3 k,dataY3 k,dataZ3 k,dataW3 k⟩
  | 4, k => ⟨quot4 k,dataOsc4 k,dataX4 k,dataY4 k,dataZ4 k,dataW4 k⟩
  | 5, k => ⟨quot5 k,dataOsc5 k,dataX5 k,dataY5 k,dataZ5 k,dataW5 k⟩
  | 6, k => ⟨quot6 k,dataOsc6 k,dataX6 k,dataY6 k,dataZ6 k,dataW6 k⟩
  | 7, k => ⟨quot7 k,dataOsc7 k,dataX7 k,dataY7 k,dataZ7 k,dataW7 k⟩
  | 8, k => ⟨quot8 k,dataOsc8 k,dataX8 k,dataY8 k,dataZ8 k,dataW8 k⟩
  | 9, k => ⟨quot9 k,dataOsc9 k,dataX9 k,dataY9 k,dataZ9 k,dataW9 k⟩
  | 10, k => ⟨quot10 k,dataOsc10 k,dataX10 k,dataY10 k,dataZ10 k,dataW10 k⟩
  | 11, k => ⟨quot11 k,dataOsc11 k,dataX11 k,dataY11 k,dataZ11 k,dataW11 k⟩
  | 12, k => ⟨quot12 k,dataOsc12 k,dataX12 k,dataY12 k,dataZ12 k,dataW12 k⟩
  | 13, k => ⟨quot13 k,dataOsc13 k,dataX13 k,dataY13 k,dataZ13 k,dataW13 k⟩
  | 14, k => ⟨quot14 k,dataOsc14 k,dataX14 k,dataY14 k,dataZ14 k,dataW14 k⟩
  | 15, k => ⟨quot15 k,dataOsc15 k,dataX15 k,dataY15 k,dataZ15 k,dataW15 k⟩
  | 16, k => ⟨quot16 k,dataOsc16 k,dataX16 k,dataY16 k,dataZ16 k,dataW16 k⟩
  | 17, k => ⟨quot17 k,dataOsc17 k,dataX17 k,dataY17 k,dataZ17 k,dataW17 k⟩
  | 18, k => ⟨quot18 k,dataOsc18 k,dataX18 k,dataY18 k,dataZ18 k,dataW18 k⟩
  | 19, k => ⟨quot19 k,dataOsc19 k,dataX19 k,dataY19 k,dataZ19 k,dataW19 k⟩
  | 20, k => ⟨quot20 k,dataOsc20 k,dataX20 k,dataY20 k,dataZ20 k,dataW20 k⟩
  | 21, k => ⟨quot21 k,dataOsc21 k,dataX21 k,dataY21 k,dataZ21 k,dataW21 k⟩
  | 22, k => ⟨quot22 k,dataOsc22 k,dataX22 k,dataY22 k,dataZ22 k,dataW22 k⟩
  | 23, k => ⟨quot23 k,dataOsc23 k,dataX23 k,dataY23 k,dataZ23 k,dataW23 k⟩
  | 24, k => ⟨quot24 k,dataOsc24 k,dataX24 k,dataY24 k,dataZ24 k,dataW24 k⟩
  | 25, k => ⟨quot25 k,dataOsc25 k,dataX25 k,dataY25 k,dataZ25 k,dataW25 k⟩
  | 26, k => ⟨quot26 k,dataOsc26 k,dataX26 k,dataY26 k,dataZ26 k,dataW26 k⟩
  | 27, k => ⟨quot27 k,dataOsc27 k,dataX27 k,dataY27 k,dataZ27 k,dataW27 k⟩
  | 28, k => ⟨quot28 k,dataOsc28 k,dataX28 k,dataY28 k,dataZ28 k,dataW28 k⟩
  | 29, k => ⟨quot29 k,dataOsc29 k,dataX29 k,dataY29 k,dataZ29 k,dataW29 k⟩
  | 30, k => ⟨quot30 k,dataOsc30 k,dataX30 k,dataY30 k,dataZ30 k,dataW30 k⟩
  | 31, k => ⟨quot31 k,dataOsc31 k,dataX31 k,dataY31 k,dataZ31 k,dataW31 k⟩
  | 32, k => ⟨quot32 k,dataOsc32 k,dataX32 k,dataY32 k,dataZ32 k,dataW32 k⟩
  | _, k => ⟨quot0 k,whole 0,whole 0,whole 0,whole 0,whole 0⟩
theorem storedMoment_checked (n:ℕ) (hn:n≤32) (k:Fin (n+1)) :
    let a:=storedMoment n k.val
    a.osc=ritzOsc n k.val ∧ a.w=ritzW n k.val ∧
    (if n=0 then a.x=whole 0 ∧ a.y=whole 0 ∧ a.z=whole 0 else
        validMoments n k.val a.q=true ∧ a.x=ritzX a.q n k.val ∧ a.y=ritzY a.q n k.val ∧ a.z=ritzZ a.q n k.val) := by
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
  · exact row11 k
  · exact row12 k
  · exact row13 k
  · exact row14 k
  · exact row15 k
  · exact row16 k
  · exact row17 k
  · exact row18 k
  · exact row19 k
  · exact row20 k
  · exact row21 k
  · exact row22 k
  · exact row23 k
  · exact row24 k
  · exact row25 k
  · exact row26 k
  · exact row27 k
  · exact row28 k
  · exact row29 k
  · exact row30 k
  · exact row31 k
  · exact row32 k
end KS.Stability.RitzMomentRows
