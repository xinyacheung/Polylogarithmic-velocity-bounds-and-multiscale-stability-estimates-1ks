import KS.Stability.SeparatedScales.ReceiverNativeCover
import KS.Stability.SeparatedScales.ReceiverEdgePowers
import KS.Stability.SeparatedScales.ReceiverWeightedClock
open Set MeasureTheory Filter SchwartzMap
namespace KS.Stability

/-- On a contiguous patch of the true receiver grid, each strong cluster
with a distinct coarse neighbour spends strictly less than the target
pressure budget after any prescribed fixed coefficient. -/
theorem separated_scale_receiver_paid_cover (F ζ : ℝ) (Fp : 0≤F) (saving : ζ+(3/10000000000+2/10000000000:ℝ)<1/24000-1/1000000) :
    ∀ B : ℝ,0<B → ∀ᶠ V : ℝ in atTop,∀ h : ℝ,0<h →
    let T:=h*V^(1/6000:ℝ)
    let S:=2*T
    let W:=7*(h*V*V^(1/12000:ℝ))
    let P:=B*V^(2-1/1000:ℝ)
    let A:=V^(1-1/1000000:ℝ)/8
    let step:=T*V^(1-1/12000:ℝ)
    ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {p epoch s a b L R : ℝ},
    ReceiverEdgeFields (φ:=φ) (hφ:=hφ) p epoch s a b h S L R V P →
    ∀ (o : ℝ) (lo hi : ℤ) (m : ℕ),0<m → V^(1/24000:ℝ)/2≤m → (m:ℝ)≤V^(1/24000:ℝ) →
    let I:=Finset.Icc lo hi
    (I.card:ℝ)≤21*V^(1/12000:ℝ) → ∀ Y : ℤ→ℝ→ℝ,
    let H:=fun u=>physicalKSGalileanHeight φ hφ p epoch (s+u)
    let strong:=receiverStrongFeet H T S a b h (2*h*A)
    let μ:=(volume : Measure ℝ).restrict (Ioc T S)
    let bad:={u : ℝ | u∈Icc T S ∧ ∃ x,strong u x ∧ m≤(I.filter (fun i=>Y i u=x)).card ∧
      ∃ j∈I.filter (fun k=>k%(m:ℤ)=0),0<abs (Y j u-x) ∧ |Y j u-x|<W}
    (∀ i∈I,o+(i:ℝ)*step∈Icc L R ∧ Y i 0=o+(i:ℝ)*step ∧
      (∀ u∈Icc 0 S,∀ v∈Icc 0 S,|Y i u-Y i v|≤V*|u-v|) ∧ actualFiniteMarkerVelocity H a b h S (Y i)) →
    ∃ cover : Set ℝ,MeasurableSet cover ∧ bad⊆cover ∧
      F*V^(ζ+(3/10000000000+2/10000000000:ℝ))*μ.real cover≤T := by
  intro B Bp
  filter_upwards [separated_scale_receiver_edge_powers B Bp,separated_scale_receiver_clock_weighted 32 F ζ saving (by norm_num) Fp,eventually_ge_atTop (1:ℝ)] with V powers clock V1
  intro h hp T S W P A step φ hφ p epoch s a b L R fields o lo hi m mp ml mh I num Y H strong μ bad grid
  obtain ⟨tp,wp,ap,rp,margin,offset⟩:=powers h hp
  have vp:=zero_lt_one.trans_le V1
  have pp : 0<P := mul_pos Bp (Real.rpow_pos_of_pos vp _)
  have stp : 0≤step:=mul_nonneg tp.le (Real.rpow_nonneg vp.le _)
  by_cases order : lo≤hi
  · obtain ⟨cover,cm,hit,cost⟩:=separated_scale_receiver_native_cover fields hp tp
      (show T≤S by dsimp only [S];linarith only [tp]) vp.le pp ap wp.le stp margin lo hi order m mp Y grid
    refine ⟨cover,cm,hit,?_⟩
    have hS : S-T=T:=by dsimp only [S];ring
    rw [hS] at cost
    have card := mh.trans (Real.rpow_le_rpow_of_exponent_le V1 (show (1/24000:ℝ)≤1/12000 by norm_num))
    have kr:=Real.rpow_nonneg vp.le (1/12000:ℝ)
    have wide : W≤32*h*V^(1+1/12000:ℝ):=by
      dsimp only [W];rw [Real.rpow_add vp 1 (1/12000:ℝ),Real.rpow_one]
      nlinarith only [mul_nonneg (mul_nonneg hp.le vp.le) kr]
    have off : 6*Real.sqrt (P*S/h)*T≤32*h*V^(1+1/12000:ℝ):=by
      apply offset.trans; nlinarith only [mul_nonneg hp.le (Real.rpow_nonneg vp.le (1+1/12000:ℝ))]
    apply clock hp wp.le rp.le (by change h*V^(1/6000:ℝ)=h*V^(2*(1/12000:ℝ));norm_num)
      (by linarith only [tp] : T≤2*T) (by linarith only [num,card,kr] : (I.card:ℝ)+(m:ℝ)-1≤32*V^(1/12000:ℝ)) wide off
      (by linarith only [ml,Real.rpow_nonneg vp.le (1/24000:ℝ)] : V^(1/24000:ℝ)/32≤m)
      (by linarith only [Real.rpow_nonneg vp.le (1-1/1000000:ℝ)] :
        V^(1-1/1000000:ℝ)/32 ≤ (V^(1-1/1000000:ℝ)/8)/2)
      (measureReal_nonneg)
    exact cost
  · refine ⟨∅,MeasurableSet.empty,?_,by simpa only [measureReal_empty,mul_zero] using tp.le⟩
    rintro u ⟨_,x,_,_,i,hits,_,_⟩
    have mI: i∈Finset.Icc lo hi:= (Finset.mem_filter.mp hits).1
    exact (order ((Finset.mem_Icc.mp mI).1.trans (Finset.mem_Icc.mp mI).2)).elim

end KS.Stability
