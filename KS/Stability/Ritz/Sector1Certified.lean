import KS.Stability.Ritz.Join
import KS.Stability.Ritz.Sector1Group0
import KS.Stability.Ritz.Sector1Group1
import KS.Stability.Ritz.Sector1Group2
import KS.Stability.Ritz.Sector1Group3
import KS.Stability.Ritz.Sector1Group4
import KS.Stability.Ritz.Sector1Group5
import KS.Stability.Ritz.Sector1Group6
import KS.Stability.Ritz.Sector1Group7
import KS.Stability.Ritz.FiniteSample
namespace KS.Stability.RitzSector1
open RitzState
def suffix7 := piece56
theorem certSuffix7 : scan affine 3584 suffix7 zero=some boundary56 := certPiece56
def suffix6 := piece48++suffix7
theorem certSuffix6 : scan affine 3072 suffix6 zero=some boundary48 := by
  exact join_scan affine 3072 3584 piece48 suffix7 _ _ _ (by rw [lengthPiece48]) certSuffix7 certPiece48
def suffix5 := piece40++suffix6
theorem certSuffix5 : scan affine 2560 suffix5 zero=some boundary40 := by
  exact join_scan affine 2560 3072 piece40 suffix6 _ _ _ (by rw [lengthPiece40]) certSuffix6 certPiece40
def suffix4 := piece32++suffix5
theorem certSuffix4 : scan affine 2048 suffix4 zero=some boundary32 := by
  exact join_scan affine 2048 2560 piece32 suffix5 _ _ _ (by rw [lengthPiece32]) certSuffix5 certPiece32
def suffix3 := piece24++suffix4
theorem certSuffix3 : scan affine 1536 suffix3 zero=some boundary24 := by
  exact join_scan affine 1536 2048 piece24 suffix4 _ _ _ (by rw [lengthPiece24]) certSuffix4 certPiece24
def suffix2 := piece16++suffix3
theorem certSuffix2 : scan affine 1024 suffix2 zero=some boundary16 := by
  exact join_scan affine 1024 1536 piece16 suffix3 _ _ _ (by rw [lengthPiece16]) certSuffix3 certPiece16
def suffix1 := piece8++suffix2
theorem certSuffix1 : scan affine 512 suffix1 zero=some boundary8 := by
  exact join_scan affine 512 1024 piece8 suffix2 _ _ _ (by rw [lengthPiece8]) certSuffix2 certPiece8
def suffix0 := piece0++suffix1
theorem certSuffix0 : scan affine 0 suffix0 zero=some boundary0 := by
  exact join_scan affine 0 512 piece0 suffix1 _ _ _ (by rw [lengthPiece0]) certSuffix1 certPiece0
theorem lengthRows : suffix0.length=4096 := by
  simp only [suffix0,suffix1,suffix2,suffix3,suffix4,suffix5,suffix6,suffix7,List.length_append,lengthPiece0,lengthPiece8,lengthPiece16,lengthPiece24,lengthPiece32,lengthPiece40,lengthPiece48,lengthPiece56]
def sample (i : ℕ) : RitzCell := suffix0[i]?.getD default
theorem allSamples : suffix0=List.ofFn (fun k : Fin 4096=>sample k.val) := by
  exact rows_ofFn suffix0 4096 lengthRows
theorem full_nominal_price (f : ℕ→ℝ) :
    let a:=ritzNominal
    let g:=fun i:ℕ=>(i:ℝ)/128
    0≤(47/50)*(∑ i∈Finset.range 4096,a (sample i).w*(f i)^2)+(∑ i∈Finset.range 4096,a (sample i).z*(f i)^2)+
      2*(∑ i∈Finset.range 4096,∑ j∈Finset.range i,(a (sample i).x+(g i-(g j+1/256))*a (sample i).y)*f i*f j)-
        (∑ i∈Finset.range 4096,a (sample i).b*f i)^2/(a affine) := by
  exact nominal_price affine sample 4096 suffix0 f allSamples boundary0 certSuffix0 (by norm_num [ritzNominal,ritzBase,affine])


end KS.Stability.RitzSector1
