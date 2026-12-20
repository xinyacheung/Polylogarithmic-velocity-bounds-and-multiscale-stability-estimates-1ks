import KS.Stability.SeparatedScales.ReceiverNativeCover
import KS.Stability.Flanks.ClusterWindows
open Set MeasureTheory Filter SchwartzMap
open scoped NNReal
namespace KS.Stability

theorem macro_flank_physical_marker_rates {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {p epoch s a b h S L R V P T o step : ℝ} (F : ReceiverEdgeFields (φ:=φ) (hφ:=hφ) p epoch s a b h S L R V P)
    (hp : 0<h) (tp : 0<T) (tS : T≤S) (vp : 0≤V) (pp : 0<P) (stp : 0≤step)
    (I : Finset ℤ) (Y : ℤ→ℝ→ℝ) :
    let H:=fun u=>physicalKSGalileanHeight φ hφ p epoch (s+u)
    (∀ i∈I,o+(i:ℝ)*step∈Icc L R ∧ Y i 0=o+(i:ℝ)*step ∧
      (∀ u∈Icc 0 S,∀ v∈Icc 0 S,|Y i u-Y i v|≤V*|u-v|) ∧ actualFiniteMarkerVelocity H a b h S (Y i)) →
    (∀ i∈I,ContinuousOn (Y i) (Icc T S)) ∧
    (∀ t∈Icc T S,∀ i∈I,∀ j∈I,i≤j → Y i t≤Y j t) ∧
    (∀ v∈Icc T S,∀ t∈Icc v S,∀ i∈I,∀ j∈I,Y i v=Y j v → Y i t=Y j t) ∧
    ∀ W : ℝ,0<W → ∀ i∈I,∀ j∈I,∀ v∈Icc T S,∀ t∈Icc v S,
      |Y j v-Y i v|≤3*W → 4*W≤|Y j t-Y i t| → W≤(t-v)*(4*W/T+6*Real.sqrt (P*S/h)) := by
  intro H grid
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
  let rho:=6*Real.sqrt (P*S/h)
  have non : 0≤rho:=by dsimp only [rho];positivity
  let A:=2*(rho+P+1)
  have ap : 0<A:=by dsimp only [A];positivity
  have a1 : 1≤A:=by dsimp only [A];linarith only [non,pp]
  have margin : 0/T+6*Real.sqrt (P*S/h)+P/A≤A/2:=by
    have H:=div_le_self pp.le a1
    change 0/T+rho+P/A≤2*(rho+P+1)/2
    rw [zero_div,zero_add];linarith only [H]
  have edges (i : ℤ) (ii : i∈I) (j : ℤ) (jj : j∈I) (ij : i≤j) :=
    separated_scale_receiver_edge_ae F hp tp tS vp pp ap margin (Z i) (Z j) K K
      (layer i ii).2.1 (layer j jj).2.1 (layer i ii).2.2.2 (layer j jj).2.2.2 (by
        intro u hu;have ut:=full hu
        exact ⟨into i ii u ut,into j jj u ut,actual_deep_wing_physical_marker_order H hp le_rfl ut.1 ut.2 hc
          _ _ (layer i ii).2.2.1 (layer j jj).2.2.1 (layer i ii).2.2.2 (layer j jj).2.2.2 (ordered ii jj ij)⟩)

  have order (t : ℝ) (ht : t∈Icc 0 S) (i : ℤ) (ii : i∈I) (j : ℤ) (jj : j∈I) (ij : i≤j) : Z i t≤Z j t:=
    actual_deep_wing_physical_marker_order H hp le_rfl ht.1 ht.2 hc _ _ (layer i ii).2.2.1 (layer j jj).2.2.1
      (layer i ii).2.2.2 (layer j jj).2.2.2 (ordered ii jj ij)
  have realPath (i : ℤ) (ii : i∈I) (t : ℝ) (ht : t∈Icc 0 S) : Z i t=Y i t:=(layer i ii).1 ht
  refine ⟨?_,?_,?_,?_⟩
  · intro i ii
    exact (layer i ii).2.1.continuous.continuousOn.congr (fun t ht=>((layer i ii).1 (full ht)).symm)
  · intro t ht i ii j jj ij
    have H:=order t (full ht) i ii j jj ij
    rwa [realPath i ii t (full ht),realPath j jj t (full ht)] at H
  · intro v hv t ht i ii j jj eq
    have tv : t∈Icc 0 S:=⟨(full hv).1.trans ht.1,ht.2⟩
    have e:= (reverse_joint_local_marker_sticking H (Z j) (Z i) hp (full hv).1 ht.1 ht.2 hc
      (layer j jj).2.2.1 (layer i ii).2.2.1 (layer j jj).2.2.2 (layer i ii).2.2.2).2
    rw [realPath i ii v (full hv),realPath j jj v (full hv),realPath i ii t tv,realPath j jj t tv] at e
    exact e eq
  intro W wp
  have one (i j : ℤ) (ii : i∈I) (jj : j∈I) (ij : i≤j) {v t : ℝ} (hv : v∈Icc T S) (ht : t∈Icc v S)
      (low : |Y j v-Y i v|≤3*W) (high : 4*W≤|Y j t-Y i t|) : W≤(t-v)*(4*W/T+rho):=by
    have tv : t∈Icc 0 S:=⟨(full hv).1.trans ht.1,ht.2⟩
    have at' (u : ℝ) (hu : u∈Icc 0 S) : |Y j u-Y i u|=Z j u-Z i u:=by
      rw [←(layer j jj).1 hu,←(layer i ii).1 hu,abs_of_nonneg (sub_nonneg.mpr (order u hu i ii j jj ij))]
    rw [at' v (full hv)] at low
    rw [at' t tv] at high
    let D:=fun u=>Z j u-Z i u
    let D':=fun u=>D u-2*W
    have old:=ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hv.1 ht.2) le_rfl) ((edges i ii j jj ij).mono fun _ x=>x.1)
    have pay:=actual_deep_wing_isolation_return (ρ:=rho+2*W/T) ht.1 tp wp (by positivity) D' (K+K)
      (LipschitzWith.of_dist_le_mul (by
        intro x y
        simpa [Real.dist_eq,D',D,sub_sub_sub_cancel_right] using
          ((layer j jj).2.1.sub (layer i ii).2.1).dist_le_mul x y))
      (show D' v≤W by dsimp only [D',D];linarith only [low])
      (show 2*W≤D' t by dsimp only [D',D];linarith only [high]) (by
        filter_upwards [old] with u hu
        change deriv D u≤D u/T+rho at hu
        change deriv (fun v=>D v-2*W) u≤(D u-2*W)/T+(rho+2*W/T)
        rw [deriv_sub_const];exact hu.trans_eq (by ring))
    convert pay using 1; ring
  intro i ii j jj v hv t ht low high
  rcases le_total i j with ij|ji
  · exact one i j ii jj ij hv ht low high
  · rw [abs_sub_comm] at low high
    exact one j i jj ii ji hv ht low high
end KS.Stability
