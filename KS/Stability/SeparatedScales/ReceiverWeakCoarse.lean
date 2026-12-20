import KS.Stability.DeepWings.ActualShortDeepCoarseSample
import KS.Stability.SeparatedScales.ReceiverPressure
import KS.Stability.SeparatedScales.ReceiverWeakInputs
import KS.Stability.FiniteIntervals.HLAdaptiveTree
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- A single fixed physical macro-grid covers every hot laboratory point
over the entire last half-window. Geometry and amplitude come from the actual
protected room at the terminal endpoint. -/
theorem separated_scale_receiver_weak_coarse {cW δW : ℝ} (wc : cW≤1/1000000000) (wg : (3/10000000000+2/10000000000:ℝ)<4*cW/3) (wr : cW/3<δW) (wδ : δW≤1/3) :
    ∀ᶠ V : ℝ in atTop,
    let r:=V^(-(1/3:ℝ))
    let h:=r^4*V^(3/4:ℝ)
    let T₀:=h*V^((1/2:ℝ)/3000)
    let S:=2*T₀
    let rad:=h*V*V^((1/2:ℝ)/6000)
    let step:=T₀*V^(1-(1/2:ℝ)/6000)
    ∃ m : ℕ,0<m ∧ V^(1/24000:ℝ)/2≤(m:ℝ) ∧ (m:ℝ)≤V^(1/24000:ℝ) ∧ V^(3/10000000000+2/10000000000:ℝ)≤(m:ℝ) ∧
    ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {d α : ℝ},1≤d →
      ∀ p : HLProtectedReceiver φ hφ V d α,
      ∀ t∈Icc p.start p.finish,∀ x,|x-p.center t|≤3*p.width → ∀ o : ℝ,
      let j:=p.layer
      let A:=j.age
      let L:=j.u+2*A*V
      let R:=j.v-2*A*V
      let s:=t-S
      let H:=fun τ=>physicalKSGalileanHeight φ hφ j.speed j.epoch (s+τ)
      ∃ Y : ℤ→ℝ→ℝ,
        (∀ i : ℤ,o+i*step∈Icc L R → Y i 0=o+i*step ∧ AbsolutelyContinuousOnInterval (Y i) 0 S ∧
          (∀ τ∈Icc 0 S,∀ u∈Icc 0 S,|Y i τ-Y i u|≤V*|τ-u|) ∧ actualFiniteMarkerVelocity H j.u j.v h S (Y i)) ∧
        ∀ u∈Icc (t-T₀) t,∀ xlab : ℝ,
          let T:=u-s
          let z:=xlab-j.speed*(u-j.epoch)
          (z∈Icc (j.u+4*A*V) (j.v-4*A*V) ∨ (u∈Icc p.start p.finish ∧ |xlab-p.center u|≤3*p.width)) → ¬receiverWeakFlankPoint φ hφ cW δW V u xlab →
          let I:=Finset.Icc ⌈(L-o)/step⌉ ⌊(R-o)/step⌋
          ∃ i∈I,i%(m:ℤ)=0 ∧ |Y i T-z|≤h*V ∧ m≤(I.filter (fun k=>Y k T=Y i T)).card ∧
            (∃ l∈Icc j.u j.v,∃ f∈Icc j.u j.v,h*V^(2-1/1000000:ℝ)/(4*V)<f-l ∧
              (∀ y∈Icc j.u j.v,shallowForesightAction (H T) h (Y i T) l≤shallowForesightAction (H T) h (Y i T) y) ∧
              ∀ y∈Icc j.u j.v,shallowForesightAction (H T) h (Y i T) f≤shallowForesightAction (H T) h (Y i T) y) ∧
            ((∃ k∈I,k%(m:ℤ)=0 ∧ 0< |Y k T-Y i T| ∧ |Y k T-Y i T|≤4*rad+2*h*V) ∨
              ∀ rp : 0<rad,V^(1-(1/1000000:ℝ))/16≤physicalTwoFlankHalfJump φ hφ rad rp u (Y i T+j.speed*(u-j.epoch))) := by
  classical
  let loss : ℝ:=3/10000000000+2/10000000000
  filter_upwards [separated_scale_receiver_powers,separated_scale_receiver_pressure,
    actual_deep_wing_short_deep_coarse_sample (κg:=1/2) (θ:=1/1000000) (j:=3/4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    separated_scale_receiver_weak_inputs wc wg wr wδ,
    (tendsto_rpow_atTop (show 0<(1/2:ℝ)/12000-loss by norm_num [loss])).eventually (eventually_ge_atTop (2:ℝ))]
    with V pars gridSource coarse inputs gain
  intro r h T₀ S rad step
  obtain ⟨m,mp,ml,mh,pick⟩:=coarse
  have vp:=zero_lt_one.trans_le pars.1
  have price:=mul_le_mul_of_nonneg_right gain (Real.rpow_nonneg vp.le loss)
  rw [←Real.rpow_add vp,sub_add_cancel] at price
  have ml' : V^(1/24000:ℝ)/2≤(m:ℝ):=by convert ml using 1; norm_num
  have mh' : (m:ℝ)≤V^(1/24000:ℝ):=by convert mh using 1; norm_num
  refine ⟨m,mp,ml',mh',((le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by simpa only [mul_comm] using price)).trans ml,?_⟩
  intro φ hφ d α d1 p t ht x hx o j A L R s H
  have Tp : 0<T₀:=pars.2.2.2.1
  obtain ⟨Y,grid,_⟩:=gridSource d1 p t ht x hx o
  refine ⟨Y,grid,?_⟩
  intro u hu xlab T z near hot I
  have hT : T∈Icc T₀ S:=by dsimp only [T,s,S];constructor <;> linarith only [hu.1,hu.2]
  have eq : s+T=u:=by dsimp only [T];ring
  obtain ⟨time,lr,lT,rT,xl,xr,capT,deep⟩:=inputs d1 p t ht x hx u hu xlab near hot
  have tpos:=Tp.trans_le hT.1
  have incl : Icc 0 T⊆Icc 0 S:=Icc_subset_Icc le_rfl hT.2
  have picked:=pick T hT φ hφ j.speed j.epoch s j.u j.v L R o z time lr lT rT xl xr capT deep Y (by
    intro i hi
    obtain ⟨base,ac,disp,vel⟩:=grid i hi
    refine ⟨base,?_,fun u hu v hv=>disp u (incl hu) v (incl hv),?_⟩
    · apply ac.mono;rwa [uIcc_of_le tpos.le,uIcc_of_le (tpos.le.trans hT.2)]
    · filter_upwards [vel] with u hu inside;exact hu (incl inside))
  rw [eq] at picked
  exact picked

end KS.Stability
