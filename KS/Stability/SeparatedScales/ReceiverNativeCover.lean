import KS.Stability.SeparatedScales.ReceiverEdgeAE
import KS.Stability.SeparatedScales.ReceiverClamp
import KS.Stability.DeepWings.ActualCoarseNonisolationClock
open Set MeasureTheory Filter SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- On one actual protected patch, the clock pays precisely for a strong
fibre having a distinct nearby coarse mark. -/
theorem separated_scale_receiver_native_cover {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {p epoch s a b h S L R V P T A W o step : ℝ} (F : ReceiverEdgeFields (φ:=φ) (hφ:=hφ) p epoch s a b h S L R V P)
    (hp : 0<h) (tp : 0<T) (tS : T≤S) (vp : 0≤V) (pp : 0<P) (ap : 0<A) (wp : 0≤W) (stp : 0≤step)
    (margin : W/T+6*Real.sqrt (P*S/h)+P/A≤A/2)
    (lo hi : ℤ) (ord : lo≤hi) (m : ℕ) (mp : 0<m) (Y : ℤ→ℝ→ℝ) :
    let I:=Finset.Icc lo hi
    let H:=fun u=>physicalKSGalileanHeight φ hφ p epoch (s+u)
    let strong:=receiverStrongFeet H T S a b h (2*h*A)
    let μ:=(volume : Measure ℝ).restrict (Ioc T S)
    let bad:={u : ℝ | u∈Icc T S ∧ ∃ x,strong u x ∧ m≤(I.filter (fun i=>Y i u=x)).card ∧
      ∃ j∈I.filter (fun k=>k%(m:ℤ)=0),0<abs (Y j u-x) ∧ |Y j u-x|<W}
    (∀ i∈I,o+(i:ℝ)*step∈Icc L R ∧ Y i 0=o+(i:ℝ)*step ∧
      (∀ u∈Icc 0 S,∀ v∈Icc 0 S,|Y i u-Y i v|≤V*|u-v|) ∧ actualFiniteMarkerVelocity H a b h S (Y i)) →
    ∃ cover : Set ℝ,MeasurableSet cover ∧ bad⊆cover ∧
      (m:ℝ)*((A/2)*μ.real cover)≤((I.card:ℝ)+(m:ℝ)-1)*(W+(S-T)*(W/T+6*Real.sqrt (P*S/h))) := by
  classical
  intro I H strong μ bad grid
  let Z:=fun i=>receiverClamp S (Y i)
  let K : ℝ≥0:=⟨V,vp⟩
  have sp:=tp.trans_le tS
  have full : Icc T S⊆Icc 0 S:=Icc_subset_Icc tp.le le_rfl
  have layer (i : ℤ) (ii : i∈I) := separated_scale_receiver_clamp H a b h S sp.le (Y i) K
    (LipschitzOnWith.of_dist_le_mul (grid i ii).2.2.1) (grid i ii).2.2.2
  have zero : (0:ℝ)∈Icc 0 S:=⟨le_rfl,sp.le⟩
  have start (i : ℤ) (ii : i∈I) : Z i 0=o+(i:ℝ)*step :=
    ((layer i ii).1 zero).trans (grid i ii).2.1
  have hc (u : ℝ) (ut : u∈Icc 0 S) : ContinuousOn (H u) (Icc a b) :=
    (show LipschitzOnWith K (H u) (Icc a b) from LipschitzOnWith.of_dist_le_mul (F.heightSpace u ut)).continuousOn
  have ordered : MonotoneOn (fun i=>Z i 0) (I:Set ℤ) := by
    intro i hi j hj ij
    have le : (i:ℝ)≤j:=by exact_mod_cast ij
    change Z i 0≤Z j 0;rw [start i hi,start j hj];linarith only [mul_le_mul_of_nonneg_right le stp]
  have into (i : ℤ) (ii : i∈I) (u : ℝ) (ut : u∈Icc 0 S) : Z i u∈Icc (L-V*S) (R+V*S) := by
    have diff:=(grid i ii).2.2.1 u ut 0 zero
    rw [(grid i ii).2.1,sub_zero,abs_of_nonneg ut.1] at diff
    rw [show Z i u = Y i u from (layer i ii).1 ut]
    have room:=(grid i ii).1
    constructor <;> linarith only [room.1,room.2,(abs_le.mp diff).1,(abs_le.mp diff).2,mul_le_mul_of_nonneg_left ut.2 vp]
  have edges (i : ℤ) (ii : i∈I) (j : ℤ) (jj : j∈I) (ij : i≤j) :=
    separated_scale_receiver_edge_ae F hp tp tS vp pp ap margin (Z i) (Z j) K K
      (layer i ii).2.1 (layer j jj).2.1 (layer i ii).2.2.2 (layer j jj).2.2.2 (by
        intro u hu;have ut:=full hu
        exact ⟨into i ii u ut,into j jj u ut,actual_deep_wing_physical_marker_order H hp le_rfl ut.1 ut.2 hc
          _ _ (layer i ii).2.2.1 (layer j jj).2.2.1 (layer i ii).2.2.2 (layer j jj).2.2.2 (ordered ii jj ij)⟩)
  have st (i : ℤ) (ii : i∈I) : MeasurableSet {u | strong u (Z i u)} :=
    (separated_scale_receiver_strong_event H (Z i)
      (F.joint.mono (Set.prod_mono full (Subset.rfl))) (layer i ii).2.1.continuous.continuousOn).measurableSet
  obtain ⟨B,bm,hit,cost⟩:=actual_deep_wing_actual_coarse_nonisolation_clock H hp tp.le tS le_rfl tp wp
    (half_pos ap) (show 0≤6*Real.sqrt (P*S/h) by positivity) hc lo hi ord I rfl Z (fun _=>K) m mp
    (fun i ii=>(layer i ii).2.2.1) (fun i ii=>(layer i ii).2.2.2) (fun i ii=>(layer i ii).2.1) ordered strong st
    (fun i ii j jj ij=>(edges i ii j jj ij).mono fun u du=>du.1)
    (fun i ii j jj ij=>(edges i ii j jj ij).mono fun u du=>du.2)
  refine ⟨B,bm,?_,cost⟩
  rintro u ⟨ut,x,sx,fib,j,jc,pos,close⟩
  apply hit
  have jt:=Finset.mem_filter.mp jc
  have eq (i : ℤ) (ii : i∈I) : Z i u=Y i u := (layer i ii).1 (full ut)
  have changeF : I.filter (fun i=>Z i u=x)=I.filter (fun i=>Y i u=x) := Finset.filter_congr (fun i hi=>by rw [eq i hi])
  refine ⟨ut,x,sx,?_,j,jc,?_,?_⟩
  · simpa only [changeF] using fib
  · simpa only [eq j jt.1] using pos
  · simpa only [eq j jt.1] using close

end KS.Stability
