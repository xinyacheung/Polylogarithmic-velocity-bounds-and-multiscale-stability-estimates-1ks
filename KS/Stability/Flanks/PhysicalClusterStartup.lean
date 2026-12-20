import KS.Stability.Flanks.ClusterStartup
import KS.Stability.Flanks.StartupPower
import KS.Stability.Flanks.PhysicalMarkerRates
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- On one real macro receiver, produce the local time windows and debit
their initial energies, uniformly over the entire protected birth band. -/
theorem macro_flank_physical_cluster_startup :
    ∃ B : ℝ,1≤B ∧ ∀ᶠ V : ℝ in atTop,
    let h:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)
    let T:=h*V^(1/6000:ℝ)
    let W:=h*V*V^(1/12000:ℝ)
    let step:=T*V^(1-1/12000:ℝ)
    ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {d α : ℝ},1≤d →
    ∀ p : HLProtectedReceiver φ hφ V d α,∀ t∈Icc p.start p.finish,∀ x,|x-p.center t|≤3*p.width →
    let S:=2*T
    let j:=p.layer
    let s:=t-S
    let L:=j.u+2*j.age*V
    let U:=j.v-2*j.age*V
    let H:=fun q=>physicalKSGalileanHeight φ hφ j.speed j.epoch (s+q)
    let I₀:=Finset.Icc ⌈L/step⌉ ⌊U/step⌋
    ∀ (m : ℕ),V^(1/24000:ℝ)/2≤(m:ℝ) → ∀ (Y : ℤ→ℝ→ℝ),
    (∀ i∈I₀,Y i 0=(i:ℝ)*step ∧ AbsolutelyContinuousOnInterval (Y i) 0 S ∧
      (∀ u∈Icc 0 S,∀ v∈Icc 0 S,|Y i u-Y i v|≤V*|u-v|) ∧ actualFiniteMarkerVelocity H j.u j.v h S (Y i)) →
    ∀ c C : ℝ,0≤C →
    let ds:=(m:ℝ)*step
    let J:=(Finset.Icc ⌈(c-C*(V*T))/ds⌉ ⌊(c+C*(V*T))/ds⌋).filter (fun k=>k*(m:ℤ)∈I₀)
    let Z:=fun k=>Y (k*(m:ℤ))
    ∃ (F : Finset (ℤ×ℤ)) (I : {p // p∈F}→Finset ℕ) (l r : {p // p∈F}→ℕ→ℝ),
    ((∑ p,(I p).card):ℝ)*(V^2*W)≤12*(1+4*C)*T*V^(3-1/24000:ℝ) ∧
    (∀ p : {p // p∈F},p.val.1∈J ∧ p.val.2∈J ∧ ∀ i∈I p,T≤l p i ∧ l p i≤r p i ∧ r p i≤2*T ∧
      ∀ t∈Icc (l p i) (r p i),(∀ j∈J,Z j t=Z p.val.1 t ↔ j∈Icc p.val.1 p.val.2) ∧
        ∀ j∈J,j∉Icc p.val.1 p.val.2 → 3*W < |Z j t-Z p.val.1 t|) ∧
    (∀ p,∀ i∈I p,∀ j∈I p,i<j → r p i≤l p j) ∧
    ∀ t∈Icc T (2*T),∀ j∈J,(∀ k∈J,Z k t=Z j t ∨ 4*W≤|Z k t-Z j t|) →
      ∃ (p : {p // p∈F}) (i : ℕ),i∈I p ∧ t∈Icc (l p i) (r p i) ∧ Z p.val.1 t=Z j t := by
  obtain ⟨B,hB,edge⟩:=separated_scale_receiver_edge_fields
  refine ⟨B,hB,?_⟩
  filter_upwards [edge,separated_scale_receiver_edge_powers B (zero_lt_one.trans_le hB),eventually_ge_atTop (1:ℝ)] with V source scale V1
  intro h T W step φ hφ d α D1 p t ht x hx S j s L U H I₀ m ml Y grid c C Cp ds J Z
  have vp:=zero_lt_one.trans_le V1
  have hp : 0<h:=by dsimp only [h];positivity
  have tp : 0<T:=by dsimp only [T];positivity
  have wp : 0<W:=by dsimp only [W];positivity
  have stepP : 0<step:=by dsimp only [step];positivity
  have mp : 0<(m:ℝ):=by linarith only [ml,Real.rpow_pos_of_pos vp (1/24000:ℝ)]
  let P:=B*V^(2-1/1000:ℝ)
  let rho:=6*Real.sqrt (P*S/h)
  have PP : 0<P:=mul_pos (zero_lt_one.trans_le hB) (Real.rpow_pos_of_pos vp _)
  have sc:=scale h hp
  have paid : rho*T≤W:=by
    apply sc.2.2.2.2.2.trans_eq
    dsimp only [W];rw [Real.rpow_add vp,Real.rpow_one];ring
  have field:=source D1 p t ht x hx
  have eqT : (1/2:ℝ)/3000=1/6000:=by norm_num
  rw [eqT] at field
  obtain ⟨membership,card⟩:=macro_flank_local_coarse_labels V1 tp Cp m ml c I₀
  have native (k : ℤ) (hk : k∈J) :
      0+(k:ℝ)*ds∈Icc L U ∧ Z k 0=0+(k:ℝ)*ds ∧
      (∀ u∈Icc 0 S,∀ v∈Icc 0 S,|Z k u-Z k v|≤V*|u-v|) ∧ actualFiniteMarkerVelocity H j.u j.v h S (Z k):=by
    have mem:=(membership k).mp hk
    have ii:=Finset.mem_Icc.mp mem.1
    have coord : ∀ i : ℤ,0+(i:ℝ)*ds=((i*(m:ℤ):ℤ):ℝ)*step:=by intro i;dsimp only [ds];push_cast;ring
    rw [coord]
    exact ⟨⟨(div_le_iff₀ stepP).mp (Int.ceil_le.mp ii.1),(le_div_iff₀ stepP).mp (Int.le_floor.mp ii.2)⟩,
      (grid _ mem.1).1,(grid _ mem.1).2.2⟩
  obtain ⟨cont,ord,stick,bar⟩:=macro_flank_physical_marker_rates field hp tp (by change T≤2*T;linarith)
    vp.le PP (mul_pos mp stepP).le J Z native
  obtain ⟨F,I,l,r,cnt,win,sep,all⟩:=macro_flank_cluster_startup J Z tp wp (show 0≤rho by dsimp only [rho];positivity)
    paid cont ord stick (bar W wp)
  refine ⟨F,I,l,r,macro_flank_startup_power V1 hp Cp ?_,win,sep,all⟩
  exact (show ((∑ p,(I p).card):ℝ)≤12*(J.card:ℝ) by exact_mod_cast cnt).trans
    (mul_le_mul_of_nonneg_left card (by norm_num))
end KS.Stability
